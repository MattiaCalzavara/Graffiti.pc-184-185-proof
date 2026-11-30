"""Request the Pages resources and validate the response bodies and HTML targets."""
from functools import partial
from html.parser import HTMLParser
from http.client import HTTPConnection
from http.server import HTTPServer, SimpleHTTPRequestHandler
from pathlib import Path
import argparse
import errno
import socket
import threading
from urllib.parse import urlsplit

DOCS = Path(__file__).resolve().parents[1] / "docs"


class Links(HTMLParser):
    def __init__(self):
        super().__init__()
        self.targets = []
        self.ids = set()

    def handle_starttag(self, tag, attrs):
        attrs = dict(attrs)
        if "id" in attrs:
            if attrs["id"] in self.ids:
                raise ValueError("Duplicate HTML id")
            self.ids.add(attrs["id"])
        for key in ("href", "src"):
            if key in attrs:
                self.targets.append(attrs[key])


class Handler(SimpleHTTPRequestHandler):
    def log_message(self, *args):
        pass


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--require-tcp", action="store_true",
                        help="require a loopback TCP listener for browser-accessible testing")
    args = parser.parse_args()
    handler = partial(Handler, directory=str(DOCS))
    try:
        server = HTTPServer(("127.0.0.1", 0), handler)
    except OSError as e:
        if args.require_tcp or e.errno not in (errno.EPERM, errno.EACCES):
            raise
        server = None
    if server:
        thread = threading.Thread(target=server.serve_forever, daemon=True)
        thread.start()
    print("Transport:", "loopback TCP" if server else "local stream socket pair (TCP bind restricted)")

    def get(name):
        if server:
            client = HTTPConnection(*server.server_address)
        else:
            client = HTTPConnection("localhost")
            a,b = socket.socketpair()
            client.sock = a
            def serve():
                with b:
                    handler(b, ("local", 0), None)
            worker = threading.Thread(target=serve)
            worker.start()
        try:
            client.request("GET", "/" + name)
            response = client.getresponse()
            body = response.read()
            if response.status != 200 or body != (DOCS / (name or "index.html")).read_bytes():
                raise ValueError(f"HTTP response mismatch for {name}")
            print("HTTP 200",name or "index.html", len(body),"bytes")
            return body
        finally:
            client.close()
            if not server:
                worker.join()

    try:
        links = Links()
        links.feed(get("").decode())
        for target in sorted(set(links.targets)):
            u = urlsplit(target)
            if u.scheme == "https" and u.netloc:
                continue
            if u.scheme or u.netloc or u.path.startswith("/") or ".." in u.path.split("/"):
                raise ValueError(target)
            if u.fragment and (u.path or u.fragment not in links.ids):
                raise ValueError(target)
            if u.path:
                if u.path not in {f.name for f in DOCS.iterdir() if f.is_file()}:
                    raise ValueError(target)
                get(u.path)
        print("All local resources and internal anchors passed.")
    finally:
        if server:
            server.shutdown()
            server.server_close()
            thread.join()


if __name__ == "__main__":
    main()
