#!/usr/bin/env python3
"""Independent exact verifier (fractions.Fraction) for the ReLU
superposition identifiability witnesses. No shared code with the C++ verifier.
Usage: verify_identifiability_py.py [--audit]
Prints "AUDIT PASS drift=0" and exits 0 iff every exact check passes and
every negative mutation control is detected.
"""
import sys
from fractions import Fraction

F = Fraction


def dot(u, v):
    return sum((a * b for a, b in zip(u, v)), F(0))


def relu(z):
    return z if z > 0 else F(0)


def apply_frame(W, b, x):
    out = []
    for i in range(len(W)):
        acc = b[i]
        for j in range(len(W)):
            acc += dot(W[i], W[j]) * x[j]
        out.append(relu(acc))
    return out


def off_diag_frobenius_sq(W):
    total = F(0)
    for i in range(len(W)):
        for j in range(len(W)):
            if i != j:
                g = dot(W[i], W[j])
                total += g * g
    return total


def make_frames():
    W1 = [(F(1), F(0)), (F(-3, 5), F(4, 5)), (F(-3, 5), F(-4, 5))]
    W2 = [(F(1), F(0)), (F(0), F(1)), (F(-1), F(0))]
    W3 = [(F(-12, 13), F(-5, 13)), (F(0), F(1)), (F(12, 13), F(-5, 13))]
    return [list(w) for w in (W1, W2, W3)]


EXPECTED_GRAMS = [
    [[F(1), F(-3, 5), F(-3, 5)],
     [F(-3, 5), F(1), F(-7, 25)],
     [F(-3, 5), F(-7, 25), F(1)]],
    [[F(1), F(0), F(-1)],
     [F(0), F(1), F(0)],
     [F(-1), F(0), F(1)]],
    [[F(1), F(-5, 13), F(-119, 169)],
     [F(-5, 13), F(1), F(-5, 13)],
     [F(-119, 169), F(-5, 13), F(1)]],
]
EXPECTED_INVARIANTS = [F(998, 625), F(1250, 625), F(45222, 28561)]


def run_checks(frames, expected_invariants):
    drift = 0

    def check(ok):
        nonlocal drift
        if not ok:
            drift += 1

    # 1. Unit norms, all pairwise inner products, Frobenius invariants.
    for f, W in enumerate(frames):
        for i in range(3):
            check(dot(W[i], W[i]) == 1)
            for j in range(3):
                check(dot(W[i], W[j]) == EXPECTED_GRAMS[f][i][j])
        check(off_diag_frobenius_sq(W) == expected_invariants[f])
    check(F(998, 625) != F(1250, 625))
    check(F(998, 625) != F(45222, 28561))
    check(off_diag_frobenius_sq(frames[0]) != off_diag_frobenius_sq(frames[1]))
    check(off_diag_frobenius_sq(frames[0]) != off_diag_frobenius_sq(frames[2]))

    # 2. Exact 1-sparse functional equality at zero bias.
    zero3 = [F(0), F(0), F(0)]
    W1, W2, _W3 = frames
    for j in range(3):
        for c in [F(0), F(1, 4), F(1, 2), F(1), F(3), F(17, 5)]:
            x = [F(0), F(0), F(0)]
            x[j] = c
            y1 = apply_frame(W1, zero3, x)
            y2 = apply_frame(W2, zero3, x)
            check(y1 == x)
            check(y2 == x)
            check(y1 == y2)

    # 3. All-8 binary-input equality at b = (-3/4,-3/4,-3/4), active check.
    bias = [F(-3, 4)] * 3
    for mask in range(8):
        x = [F(1) if (mask >> k) & 1 else F(0) for k in range(3)]
        check(apply_frame(W1, bias, x) == apply_frame(frames[2], bias, x))
    for j in range(3):
        x = [F(0), F(0), F(0)]
        x[j] = F(1)
        val = apply_frame(W1, bias, x)[j]
        check(val == F(1, 4))
        check(val > 0)

    # 4. Exact 2-sparse continuous recovery of every Gram entry.
    biases = [[F(-3, 4)] * 3, [F(0)] * 3, [F(-1, 2), F(-1, 4), F(0)]]
    for W in frames:
        for b in biases:
            for i in range(3):
                check(b[i] > -1)
                t = (1 + b[i]) / 2
                check(t > 0)
                for j in range(3):
                    # x = e_i + t e_j (twoSparse reading when i == j).
                    x = [F(0), F(0), F(0)]
                    x[i] += 1
                    x[j] += t
                    y = apply_frame(W, b, x)
                    g = dot(W[i], W[j])
                    pre = 1 + b[i] + t * g
                    check(pre > 0)
                    check(y[i] == pre)
                    recovered = (y[i] - 1 - b[i]) / t
                    check(recovered == g)
                    check(recovered - g == 0)
    return drift


def main(argv):
    if len(argv) > 2 or (len(argv) == 2 and argv[1] != "--audit"):
        print("usage: verify_identifiability_py.py [--audit]", file=sys.stderr)
        return 2

    frames = make_frames()
    drift = run_checks(frames, EXPECTED_INVARIANTS)

    # 5. Negative mutation controls: each mutation must be detected.
    for which, idx, delta in ((0, (0, 0), F(1, 10)),
                              (0, (1, 0), F(1, 7)),
                              (2, (2, 1), F(1, 11))):
        mutated = [[tuple(col) for col in W] for W in frames]
        mutated = [list(W) for W in mutated]
        # Rebuild as mutable list-of-lists for the chosen frame.
        mutated = [list(map(list, W)) for W in frames]
        r, c = idx
        mutated[which][r][c] = mutated[which][r][c] + delta
        mutated = [[tuple(col) for col in W] for W in mutated]
        if run_checks(mutated, EXPECTED_INVARIANTS) == 0:
            drift += 1  # mutation went undetected

    if drift == 0:
        print("AUDIT PASS drift=0")
        return 0
    print(f"AUDIT FAIL drift={drift}")
    return 1


if __name__ == "__main__":
    sys.exit(main(sys.argv))
