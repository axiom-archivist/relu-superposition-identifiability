// Exact rational verifier for ReLU superposition identifiability witnesses.
// All arithmetic is exact integer rational arithmetic on 64-bit integers.
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <string>
#include <vector>

namespace {

long long llgcd(long long a, long long b) {
    if (a < 0) a = -a;
    if (b < 0) b = -b;
    return std::gcd(a, b);
}

struct Rat {
    long long n; // numerator
    long long d; // denominator, always > 0, fraction reduced

    Rat() : n(0), d(1) {}
    Rat(long long num_, long long den_) : n(num_), d(den_) {
        if (d == 0) {
            n = 0;
            d = 1;
            return;
        }
        if (d < 0) {
            n = -n;
            d = -d;
        }
        long long g = llgcd(n, d);
        if (g > 0) {
            n /= g;
            d /= g;
        }
    }
    Rat(long long v) : n(v), d(1) {}
};

Rat operator+(const Rat& a, const Rat& b) {
    return Rat(a.n * b.d + b.n * a.d, a.d * b.d);
}
Rat operator-(const Rat& a, const Rat& b) {
    return Rat(a.n * b.d - b.n * a.d, a.d * b.d);
}
Rat operator*(const Rat& a, const Rat& b) { return Rat(a.n * b.n, a.d * b.d); }
Rat operator/(const Rat& a, const Rat& b) { return Rat(a.n * b.d, a.d * b.n); }
bool operator==(const Rat& a, const Rat& b) { return a.n == b.n && a.d == b.d; }
bool operator!=(const Rat& a, const Rat& b) { return !(a == b); }
bool operator>(const Rat& a, const Rat& b) { return a.n * b.d > b.n * a.d; }

Rat rat_abs(const Rat& a) { return a.n < 0 ? Rat(-a.n, a.d) : a; }
Rat relu(const Rat& z) { return z > Rat(0) ? z : Rat(0); }

using Vec = std::vector<Rat>;
using Frame = std::vector<Vec>; // Frame[j] is a vector in R^2, j = 0..2

Rat dot2(const Vec& u, const Vec& v) {
    Rat s(0);
    for (std::size_t t = 0; t < u.size(); ++t) s = s + u[t] * v[t];
    return s;
}

// f_{W,b}(x)_i = relu( sum_j <w_i,w_j> x_j + b_i ), for m = 3 inputs.
Vec apply_frame(const Frame& W, const Vec& b, const Vec& x) {
    Vec out(W.size(), Rat(0));
    for (std::size_t i = 0; i < W.size(); ++i) {
        Rat acc = b[i];
        for (std::size_t j = 0; j < W.size(); ++j) acc = acc + dot2(W[i], W[j]) * x[j];
        out[i] = relu(acc);
    }
    return out;
}

Rat off_diag_frobenius_sq(const Frame& W) {
    Rat s(0);
    for (std::size_t i = 0; i < W.size(); ++i) {
        for (std::size_t j = 0; j < W.size(); ++j) {
            if (i != j) {
                Rat g = dot2(W[i], W[j]);
                s = s + g * g;
            }
        }
    }
    return s;
}

Frame make_W1() {
    return Frame{Vec{Rat(1), Rat(0)}, Vec{Rat(-3, 5), Rat(4, 5)},
                 Vec{Rat(-3, 5), Rat(-4, 5)}};
}
Frame make_W2() {
    return Frame{Vec{Rat(1), Rat(0)}, Vec{Rat(0), Rat(1)}, Vec{Rat(-1), Rat(0)}};
}
Frame make_W3() {
    return Frame{Vec{Rat(-12, 13), Rat(-5, 13)}, Vec{Rat(0), Rat(1)},
                 Vec{Rat(12, 13), Rat(-5, 13)}};
}

// Returns number of failed exact checks (drift).
long long run_checks(const Frame& W1, const Frame& W2, const Frame& W3,
                     const Rat& expect1, const Rat& expect2, const Rat& expect3) {
    long long drift = 0;
    auto fail_if = [&drift](bool ok) {
        if (!ok) ++drift;
    };

    const Frame* frames[3] = {&W1, &W2, &W3};
    const Rat expects[3] = {expect1, expect2, expect3};
    const Rat gram_expected[3][3][3] = {
        {{Rat(1), Rat(-3, 5), Rat(-3, 5)},
         {Rat(-3, 5), Rat(1), Rat(-7, 25)},
         {Rat(-3, 5), Rat(-7, 25), Rat(1)}},
        {{Rat(1), Rat(0), Rat(-1)}, {Rat(0), Rat(1), Rat(0)}, {Rat(-1), Rat(0), Rat(1)}},
        {{Rat(1), Rat(-5, 13), Rat(-119, 169)},
         {Rat(-5, 13), Rat(1), Rat(-5, 13)},
         {Rat(-119, 169), Rat(-5, 13), Rat(1)}}};
    for (int f = 0; f < 3; ++f) {
        for (int i = 0; i < 3; ++i) {
            // Unit norm.
            fail_if(dot2((*frames[f])[i], (*frames[f])[i]) == Rat(1));
            for (int j = 0; j < 3; ++j) {
                // Every exact pairwise inner product.
                fail_if(dot2((*frames[f])[i], (*frames[f])[j]) == gram_expected[f][i][j]);
            }
        }
        // Off-diagonal Gram Frobenius invariant (sum over i != j of G_ij^2).
        fail_if(off_diag_frobenius_sq(*frames[f]) == expects[f]);
    }
    // Distinct invariants.
    fail_if(Rat(998, 625) != Rat(1250, 625));
    fail_if(Rat(998, 625) != Rat(45222, 28561));
    fail_if(off_diag_frobenius_sq(W1) != off_diag_frobenius_sq(W2));
    fail_if(off_diag_frobenius_sq(W1) != off_diag_frobenius_sq(W3));

    // (2) 1-sparse functional equality at zero bias.
    const Vec zero_bias{Rat(0), Rat(0), Rat(0)};
    const Rat cs[6] = {Rat(0), Rat(1, 4), Rat(1, 2), Rat(1), Rat(3), Rat(17, 5)};
    for (int j = 0; j < 3; ++j) {
        for (const Rat& c : cs) {
            Vec x{Rat(0), Rat(0), Rat(0)};
            x[j] = c;
            Vec y1 = apply_frame(W1, zero_bias, x);
            Vec y2 = apply_frame(W2, zero_bias, x);
            for (int k = 0; k < 3; ++k) {
                fail_if(y1[k] == x[k]);
                fail_if(y2[k] == x[k]);
                fail_if(y1[k] == y2[k]);
            }
        }
    }

    // (3) All-8 binary-input equality at b = (-3/4,-3/4,-3/4).
    const Vec bias3{Rat(-3, 4), Rat(-3, 4), Rat(-3, 4)};
    for (int mask = 0; mask < 8; ++mask) {
        Vec x{Rat(0), Rat(0), Rat(0)};
        for (int k = 0; k < 3; ++k) {
            if ((mask & (1 << k)) != 0) x[k] = Rat(1);
        }
        Vec y1 = apply_frame(W1, bias3, x);
        Vec y3 = apply_frame(W3, bias3, x);
        for (int k = 0; k < 3; ++k) fail_if(y1[k] == y3[k]);
    }
    for (int j = 0; j < 3; ++j) {
        Vec x{Rat(0), Rat(0), Rat(0)};
        x[j] = Rat(1);
        Vec y1 = apply_frame(W1, bias3, x);
        fail_if(y1[j] == Rat(1, 4));
        fail_if(y1[j] > Rat(0));
    }

    // (4) 2-sparse continuous recovery of every Gram entry.
    const Vec biases[3] = {Vec{Rat(-3, 4), Rat(-3, 4), Rat(-3, 4)},
                           Vec{Rat(0), Rat(0), Rat(0)},
                           Vec{Rat(-1, 2), Rat(-1, 4), Rat(0)}};
    for (int f = 0; f < 3; ++f) {
        for (const Vec& b : biases) {
            for (int i = 0; i < 3; ++i) {
                fail_if(b[i] > Rat(-1));
                Rat t = (Rat(1) + b[i]) / Rat(2); // (1 + b_i)/2 > 0
                fail_if(t > Rat(0));
                for (int j = 0; j < 3; ++j) {
                    // x = e_i + t e_j, read as the twoSparse expansion.
                    Vec x{Rat(0), Rat(0), Rat(0)};
                    x[i] = x[i] + Rat(1);
                    x[j] = x[j] + t;
                    Vec y = apply_frame(*frames[f], b, x);
                    // Pre-activation in coordinate i must be > 0, so
                    // y_i = 1 + b_i + t * G_ij and G_ij is recovered exactly.
                    Rat pre = Rat(1) + b[i] + t * dot2((*frames[f])[i], (*frames[f])[j]);
                    // For i == j the twoSparse expansion gives (1+t) e_i,
                    // whose pre-activation is (1+t) + b_i; the same formula
                    // 1 + b_i + t * G_ii gives exactly that value, and
                    // pre > 0 holds in all cases checked here.
                    fail_if(pre > Rat(0));
                    fail_if(y[i] == pre);
                    Rat recovered = (y[i] - Rat(1) - b[i]) / t;
                    fail_if(recovered == dot2((*frames[f])[i], (*frames[f])[j]));
                    fail_if(rat_abs(recovered - dot2((*frames[f])[i], (*frames[f])[j])) ==
                            Rat(0));
                }
            }
        }
    }
    return drift;
}

} // namespace

int main(int argc, char** argv) {
    bool audit = false;
    if (argc == 1) {
        audit = true;
    } else if (argc == 2 && std::string(argv[1]) == "--audit") {
        audit = true;
    }
    if (!audit) {
        std::cerr << "usage: verify_identifiability [--audit]\n";
        return 2;
    }

    Frame W1 = make_W1();
    Frame W2 = make_W2();
    Frame W3 = make_W3();

    long long drift = run_checks(W1, W2, W3, Rat(998, 625), Rat(1250, 625),
                                 Rat(45222, 28561));

    // (5) Negative mutation controls: each mutation must be detected.
    {
        Frame M = W1;
        M[0][0] = M[0][0] + Rat(1, 10); // shift one entry: breaks unit norm
        long long d = run_checks(M, W2, W3, Rat(998, 625), Rat(1250, 625),
                                 Rat(45222, 28561));
        if (d == 0) ++drift; // mutation went undetected
    }
    {
        Frame M = W1;
        M[1][0] = M[1][0] + Rat(1, 7); // mutate an off-diagonal Gram entry
        long long d = run_checks(M, W2, W3, Rat(998, 625), Rat(1250, 625),
                                 Rat(45222, 28561));
        if (d == 0) ++drift;
    }
    {
        Frame M = W3;
        M[2][1] = M[2][1] + Rat(1, 11); // mutate the third witness as well
        long long d = run_checks(W1, W2, M, Rat(998, 625), Rat(1250, 625),
                                 Rat(45222, 28561));
        if (d == 0) ++drift;
    }

    if (drift == 0) {
        std::cout << "AUDIT PASS drift=0\n";
        return 0;
    }
    std::cout << "AUDIT FAIL drift=" << drift << "\n";
    return 1;
}
