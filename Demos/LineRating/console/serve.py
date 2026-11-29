# /// script
# requires-python = ">=3.12"
# dependencies = []
# ///
"""Serves the repository's root on port 8999 of every interface, IPv4 and IPv6, for the line
rating console at /Demos/LineRating/console/, which loads /build/verified/linerating.wasm unless
its query parameter `module` names another URL.

    uv run Demos/LineRating/console/serve.py

Every response carries `Cache-Control: no-store`, so that a reload fetches a rebuilt module.
"""
import http.server
import pathlib
import socket

ROOT = pathlib.Path(__file__).resolve().parents[3]
PORT = 8999


class Handler(http.server.SimpleHTTPRequestHandler):
    extensions_map = {**http.server.SimpleHTTPRequestHandler.extensions_map,
                      ".js": "text/javascript", ".mjs": "text/javascript",
                      ".wasm": "application/wasm"}

    def __init__(self, *args, **kwargs):
        super().__init__(*args, directory=str(ROOT), **kwargs)

    def end_headers(self):
        self.send_header("Cache-Control", "no-store")
        super().end_headers()


class Server(http.server.ThreadingHTTPServer):
    address_family = socket.AF_INET6

    def server_bind(self):
        self.socket.setsockopt(socket.IPPROTO_IPV6, socket.IPV6_V6ONLY, 0)
        super().server_bind()


def main():
    server = Server(("::", PORT), Handler)
    print(f"http://{socket.gethostname()}:{PORT}/Demos/LineRating/console/", flush=True)
    try:
        server.serve_forever()
    except KeyboardInterrupt:
        pass


if __name__ == "__main__":
    main()
