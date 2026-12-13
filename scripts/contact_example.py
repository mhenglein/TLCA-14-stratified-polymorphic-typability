"""Run two finite examples of the untyped rules. No type data or decision test."""

from dataclasses import dataclass, field


# An integer denotes a de Bruijn variable. Tuples of length one and two
# denote lambda and application. Both examples are closed.
I = (0,)
D = ((0, 0),)


def signal(reply):
    return reply[:1] if reply[0] == "C" else reply


@dataclass
class Board:
    free: int = 1
    jobs: list = field(default_factory=list)
    posts: dict = field(default_factory=dict)
    sends: list = field(default_factory=list)
    copies: list = field(default_factory=list)
    probes: list = field(default_factory=list)

    def fresh(self):
        # Using new address IDs keeps the same graph as shifting all old IDs.
        self.free += 1
        return self.free - 1

    def keys(self):
        total = sum(i for i, _, _ in self.probes)
        total += sum(sum(js) for js, _, _ in self.sends + self.copies)
        for replies in self.posts.values():
            for u in replies:
                if u[0] == "C":
                    total += sum(u[1])
                elif u[0] == "T":
                    total += u[1]
        return (total + 1, total + 2)

    def post(self, x, u):
        self.posts.setdefault(x, []).append(u)

    def guard(self, keys, addresses, budget=0):
        self.probes.extend((i, budget, x) for i in keys for x in addresses)

    def twin(self, table, ab, cd):
        self.copies.extend((table, x, y) for x, y in zip(ab, cd, strict=True))

    def job(self):
        js = self.keys()
        env, term, x = self.jobs.pop(0)
        self.guard(js, env)
        if isinstance(term, int):
            self.sends.append((js, env[term], x))
            return f"read {env[term]} -> {x}"
        a, b = self.fresh(), self.fresh()
        if len(term) == 1:
            self.post(x, ("C", js, a, b))
            self.jobs.append(([a] + env, term[0], b))
            return f"lambda {x}({a},{b})"
        f, u = term
        self.sends.append((js, b, x))
        if isinstance(f, tuple) and len(f) == 1:
            self.jobs.extend([(env, u, a), ([a] + env, f[0], b)])
            return f"share argument {a}, body {b} -> {x}"
        c = self.fresh()
        ks = tuple(i + 2 for i in js)
        self.post(c, ("C", ks, a, b))
        self.guard(ks, (a, b))
        self.jobs.extend([(env, f, c), (env, u, a)])
        return f"apply {c}({a},{b}), return -> {x}"

    def send(self, j):
        ks = self.keys()
        js, x, y = self.sends.pop(j)
        u = self.posts[x][0]
        if u[0] == "C":
            a, b, c, d = (self.fresh() for _ in range(4))
            self.post(x, ("C", ks, a, b))
            self.post(y, ("C", js, c, d))
            table = {i: self.fresh() for i in ks}
            self.twin(table, (a, b), (c, d))
            self.guard(ks, (a, b), 1)
            self.guard(ks, table.values())
        elif u[0] == "T":
            self.post(y, ("*",) if u[1] in js else u)
        return f"send {x} -> {y}"

    def meet(self, x, index):
        ks = self.keys()
        first = self.posts[x][0]
        other = self.posts[x].pop(index)
        if first[0] != "C" or other[0] != "C":
            raise ValueError("conflict")
        ab = (self.fresh(), self.fresh())
        cells = [self.fresh() for _ in ks]
        for i, z in zip(ks, cells, strict=True):
            self.post(z, ("T", i))
        for _, names, p, q in (first, other):
            self.twin(dict(zip(names, cells, strict=True)), (p, q), ab)
            self.guard(ks, (p, q))
        return f"meet at {x} -> {ab}"

    def replay(self, j, pick):
        ks = self.keys()
        table, x, y = self.copies.pop(j)
        src = self.posts.get(x, [])
        u = (src or self.posts[y])[0]
        name = f"replay {x} -> {y}"
        i = None
        if src:
            if u[0] == "T" and u[1] in table:
                i = u[1]
        elif table:
            slot = pick()
            if slot:
                i = list(table)[slot - 1]
            name += f" [backwards, ticket {slot}]"
        if i is not None:
            if any(t != ("T", i) for t in src):
                raise ValueError("wrong source")
            self.post(x, ("T", i))
            self.copies.append(({}, y, table[i]))
            return name + f" intercept at {table[i]}"
        if any(signal(t) != signal(u) for t in src + self.posts.get(y, [])):
            raise ValueError("incompatible signals")
        if u[0] == "T" and u[1] in table:
            raise ValueError("private token")
        if u[0] == "C":
            a, b, c, d = (self.fresh() for _ in range(4))
            self.post(x, ("C", ks, a, b))
            self.post(y, ("C", ks, c, d))
            self.twin(table, (a, b), (c, d))
            self.guard(ks, table.values())
        else:
            self.post(x, u)
            self.post(y, u)
        return name + " copy " + u[0]

    def step(self, pick):
        if self.jobs:
            return self.job()
        for j, (_, x, _) in enumerate(self.sends):
            if x in self.posts:
                return self.send(j)
        for x, replies in self.posts.items():
            for j, u in enumerate(replies):
                if u != replies[0]:
                    return self.meet(x, j)
        for active in (True, False):
            for j, (_, x, y) in enumerate(self.copies):
                if (x in self.posts) == active and (active or y in self.posts):
                    return self.replay(j, pick)
        return None

    def check(self):
        # The visible tokens at each address with their greatest level.
        memo = {}
        stack = set()

        def visits(x):
            if x in stack:
                raise ValueError("cycle")
            if x in memo:
                return memo[x]
            stack.add(x)
            result = {}
            for u in self.posts.get(x, []):
                if u[0] == "T":
                    result[u[1]] = max(1, result.get(u[1], 0))
                elif u[0] == "C":
                    for y in u[2:]:
                        for i, level in visits(y).items():
                            if i not in u[1]:
                                result[i] = max(result.get(i, 0), 1 + level)
            stack.remove(x)
            memo[x] = result
            return result

        for x in self.posts:
            visits(x)
        for i, budget, x in self.probes:
            if visits(x).get(i, 0) > budget:
                raise ValueError(f"probe at {x} exceeds {budget}")


def run(term, tickets, count, expected_error=None):
    """Follow precisely this schedule. Count validates a trace, never rejects a term."""
    board = Board(jobs=[([], term, 0)])
    stream = iter(tickets)
    for k in range(1, count + 1):
        action = board.step(lambda: next(stream))
        if action is None:
            raise AssertionError("early silence")
        if not expected_error or k == count:
            print(f"{k:2d}  {action}")
        try:
            board.check()
        except ValueError as exc:
            if k != count or str(exc) != expected_error:
                raise
            print("This move fails:", exc)
            return
    if expected_error or next(stream, None) is not None:
        raise AssertionError("unexpected continuation")
    if board.step(lambda: -1) is not None:
        raise AssertionError("another demand is enabled")
    print(f"Safe silence. {len(board.copies)} idle replays, "
          f"{len(board.sends)} sleeping sends, {len(board.probes)} probes.")


if __name__ == "__main__":
    print("Order two. I I")
    run((I, I), [], 8)
    print("\nOrder two. D I")
    run((D, I), [0, 1, 1, 1, 1, 1, 0], 48)
    print("\nD I again, changing only the last choice. Steps 1 to 42 are the same.")
    run((D, I), [0, 1, 1, 1, 1, 1, 1], 43, "probe at 6 exceeds 0")
