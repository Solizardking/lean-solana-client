"""Durable, atomic delivery dedupe backed by SQLite (stdlib)."""
import sqlite3, threading, time


class DurableDedupe:
    def __init__(self, path, ttl=7 * 86400):
        self.ttl, self.lock = ttl, threading.Lock()
        self.db = sqlite3.connect(path, check_same_thread=False, isolation_level=None)
        self.db.execute("PRAGMA journal_mode=WAL")
        self.db.execute("CREATE TABLE IF NOT EXISTS deliveries (id TEXT PRIMARY KEY, ts REAL NOT NULL)")

    def first_time(self, delivery_id):
        if not delivery_id:
            return False
        now = time.time()
        with self.lock:
            self.db.execute("DELETE FROM deliveries WHERE ts < ?", (now - self.ttl,))
            cur = self.db.execute("INSERT OR IGNORE INTO deliveries (id, ts) VALUES (?, ?)", (delivery_id, now))
            return cur.rowcount == 1
