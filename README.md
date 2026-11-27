# Odd prime divisors and the exceptional set of Cloitre’s LCM recurrence

**Charles Backman** · Independent research note · AI-assisted

The [follow-up note](prime-or-one.md) certifies the one-or-prime property through input ten quadrillion and gives complete counts, over the infinite sequence, for every odd prime up to 33,333. It includes the proof, checkers, and a downloadable table.

Let $x_1=1$ and $x_n=2x_{n-1}+\operatorname{lcm}(x_{n-1},n)$ for $n\ge2$. Write $Q(n)=x_n/x_{n-1}-2$. Thus $x_n$ is A135507 and $Q(n)$ is A135508 at OEIS index $n-1$. Keeping the input $n$ explicit matters when discussing primes. [A135507](https://oeis.org/A135507) · [A135508](https://oeis.org/A135508)

**Theorem 1.** For each odd prime $q$, only finitely many $n$ satisfy $q\mid Q(n)$. In fact, writing $v_q$ for the exponent of $q$ in a positive integer,

$$\liminf_{N\to\infty}\frac{v_q(x_N)\log N}{N}\ \ge\ \frac{q}{(q-1)^2}.$$

The finiteness of occurrences of individual odd primes is recorded in the OEIS comments. The theorem also excludes sufficiently late *composite* multiples of each fixed odd prime.

**Theorem 2.** Let $E(X)$ count all primes $p\le X$ with $Q(p)\ne p$. Then

$$E(X)\ll X/(\log X)^2.$$

In particular, the primes at which the equality fails have convergent reciprocal sum. McEachen conjectures $Q(p)=p$ whenever $p-2$ is not prime. The bound includes upper twin primes among its possible exceptions. It proves the conjectured equality for a set of relative density one among all primes and among the eligible primes. The latter set has positive relative lower density since it contains all primes $p>5$ congruent to $2$ modulo $3$.

## 1. When can a prime first enter the product?

Factoring the defining recurrence gives

$$Q(n)=\frac{n}{\gcd(n,x_{n-1})},\qquad x_n=\prod_{j=2}^n(2+Q(j)).$$

In particular $Q(j)\mid j$ and divisibility of $x_n$ by any fixed integer persists. For a prime $p\ge5$, $Q(p)$ is either $1$ or $p$. To get $1$, some earlier multiplier must be divisible by $p$. For $j\le p-3$ all multipliers are at most $j+2<p$. At $j=p-1$ the only candidate is $2+Q(j)=p$, impossible because $p-2$ does not divide $p-1$. At $j=p-2$ equality holds precisely when $Q(p-2)=p-2$. We obtain the exact criterion

$$Q(p)=1\quad\Longleftrightarrow\quad \gcd(p-2,x_{p-3})=1.\tag{1}$$

Since $x_4=60$, (1) implies $Q(r)=r$ whenever $r>5$ is prime and $r\equiv2\pmod 3$. Each such $r$ contributes the entire factor $r+2$ to $x_r$. These observations are prior work. The Open Math Agents reductions contain the prime criterion and the corresponding witness lemma. [Prime criterion](https://github.com/GuillaumeBAUD-coder/open-math-agents/blob/629fa9bf766f106b14a44f959ca7d87352c52a4e/reductions/OeisA135508.conjecture.R1.lean) · [Witness lemma](https://github.com/GuillaumeBAUD-coder/open-math-agents/blob/629fa9bf766f106b14a44f959ca7d87352c52a4e/reductions/OeisA135508.conjecture.R1.H2.R1.lean)

## 2. A small prime factor forces the predicted value

There are absolute constants $C,L>0$ such that every prime $q\ge5$ has a prime witness $r>5$ with

$$r\equiv2\pmod3,\qquad r\equiv-2\pmod q,\qquad r\le Cq^L.$$

Indeed the Chinese remainder theorem specifies one reduced class modulo $3q$. Linnik’s theorem bounds its least prime. Neither $2$ nor $3$ is a representative prime, and $5$ could occur only for $q=7$. For $q=7$ take $r=47$ and enlarge $C$ if necessary. Thus $q\mid x_n$ for every $n\ge Cq^L$. The same conclusion holds for $q=2,3$ after adjusting $C$, since both divide $x_4$. [Koukoulopoulos, *The Distribution of Prime Numbers*, Theorem 27.1](https://dms.umontreal.ca/~koukoulo/documents/publications/primes.pdf)

Fix $0<\delta<1/L$, decreasing it if necessary to meet the sieve bound below and to ensure $\delta<1$. Suppose $X/2<p\le X$ is prime and $Q(p)=1$. For sufficiently large $X$, a prime $q\le X^\delta$ dividing $p-2$ would satisfy $Cq^L\le X/2-3\le p-3$. This contradicts (1). Thus both $p$ and $p-2$ have no prime factor at most $X^\delta$.

The standard two-residue upper-bound sieve gives $\ll X/(\log z)^2$ integers $m\le X$ for which neither $m$ nor $m+2$ has a prime factor at most $z$, for $2\le z\le X^{\delta_0}$ with a sufficiently small absolute $\delta_0>0$. Its local factors exclude two residue classes modulo every odd prime and one modulo $2$. Apply this estimate with $m=p-2$ and $z=X^\delta$. Summing the dyadic intervals down to $\sqrt X$ costs only a geometric factor, and the smaller primes contribute at most $\sqrt X$. This proves Theorem 2. Partial summation gives convergence of the reciprocal sum because the integral of $1/(t\log^2 t)$ converges at infinity. [Tao, *Sieving and expanders*, Exercise 3(i)](https://terrytao.wordpress.com/2012/03/01/254b-notes-7-sieving-and-expanders/)

## 3. Repeated prime factors and Theorem 1

Fix an odd prime $q$ and an integer $j\ge1$. The class $-2$ is invertible modulo $q^j$. By the prime number theorem in arithmetic progressions, the number of primes $r\le N$ in that class is asymptotic to $N/(\varphi(q^j)\log N)$. Removing all exceptions from Theorem 2 changes this by $O(N/\log^2 N)$. At each surviving prime $r$, the actual multiplier is $2+Q(r)=2+r$, divisible by $q^j$. This argument works also at $q=3$, since Theorem 2 already counts exceptions in all residue classes. [Soprounov, *A Short Proof of the Prime Number Theorem for Arithmetic Progressions*](https://academic.csuohio.edu/soprunov-ivan/wp-content/uploads/sites/93/2023/02/primes.pdf)

For fixed $J$, count these contributions for $1\le j\le J$. A multiplier divisible by $q^a$ contributes once at each level up to $\min(a,J)$, exactly as allowed by its valuation. Taking the lower limit as $N\to\infty$ gives

$$\liminf_{N\to\infty}\frac{v_q(x_N)\log N}{N}\ge\sum_{j=1}^J\frac1{\varphi(q^j)}.$$

Now let $J\to\infty$. The geometric series sums to $q/(q-1)^2$. Only fixed-modulus prime number theorems were used. Finally $v_q(n)\le\log_q n$, whereas $v_q(x_{n-1})$ eventually exceeds this bound. The gcd in $Q(n)$ therefore cancels every factor $q$ in $n$. This proves Theorem 1.

## 4. A sharper bound for McEachen’s actual exceptions

**Theorem 3.** Restrict the count to primes $p$ for which $p-2$ is composite. Then

$$\#\{p\le X:p\text{ prime},\ p-2\text{ composite},\ Q(p)\ne p\}
\ll \frac{X\log\log X}{(\log X)^3}.$$

Consider $X/2<p\le X$ and write $q$ for the least prime divisor of $p-2$. For large $X$ an exception must have $q\ge5$ by (1). Set $Y=X/4$ and $D=\sqrt X/(\log X)^B$ with $B$ a sufficiently large fixed constant. For each prime $5\le q\le D$, let $a_q$ denote the reduced class modulo $3q$ used in §2. A witness prime $5<r\le Y$ in that class would rule out every exception in this interval with this factor $q$.

Call $q$ bad if no such witness exists. Then $\pi(Y;3q,a_q)\le1$, whereas $\operatorname{li}(Y)/\varphi(3q)\gg X/(q\log X)$ uniformly in this range. By Bombieri–Vinogradov in its prime-counting form, choosing $B$ large enough that $3D$ lies within its level for $Y$,

$$\sum_{q\text{ bad}}\frac{X}{q\log X}
\ll\sum_{d\le3D}\max_{(a,d)=1}
\left|\pi(Y;d,a)-\frac{\operatorname{li}(Y)}{\varphi(d)}\right|
\ll\frac{X}{(\log X)^5}.$$

Even counting every integer $p\equiv2\pmod q$ costs $O(X/q)$ per bad modulus. The resulting contribution is $O(X/(\log X)^4)$. The maximum over reduced residues is important here because $a_q$ varies with $q$. [Koukoulopoulos, Theorem 18.9 and Chapter 26](https://dms.umontreal.ca/~koukoulo/documents/publications/primes.pdf)

It remains to treat $D<q\le\sqrt X$. Since $D^3>X$ for sufficiently large $X$, we have $p-2=qs$ with $s\ge q$ prime, allowing $s=q$. Fix $q$ and put $T=X/q$. For $s\le T$ both $s$ and $qs+2$ must be prime. Apply the dimension-two upper-bound sieve to $s$ using primes $\ell\le T^\eta$, for a sufficiently small fixed $\eta>0$. Here $q>T^\eta$ and $s,qs+2>T^\eta$. For odd $\ell$ the two forbidden classes are $0$ and $-2/q$ modulo $\ell$, distinct since $\ell\nmid 2q$. At $2$ there is one class. These local counts are independent of $q$; for squarefree $d$ the counting error is at most the number of forbidden residue combinations, at most $2^{\omega(d)}$, by the Chinese remainder theorem. Thus the same upper-bound sieve as in §2 gives $O(T/\log^2 T)$ uniformly. [General upper-bound sieve](https://terrytao.wordpress.com/2015/01/21/254a-notes-4-some-sieve-theory/)

Throughout this range $\log T\asymp\log X$. Also $\sum_{D<q\le\sqrt X, q\text{ prime}}1/q\ll\log\log X/\log X$: divide the interval into $O(\log\log X)$ dyadic pieces and apply the elementary upper bound $\pi(2u)\ll u/\log u$ to each. Summing the estimates for $s$ over $q$ and then summing the intervals for $p$ proves Theorem 3.

For every upper twin prime $p>7$, its lower twin $r=p-2$ is $2$ modulo $3$ and exceeds $5$. Hence $Q(r)=r$, the multiplier at $r$ is $p$, and $Q(p)=1$. Consequently the number of prime inputs missed by the recurrence differs from the count of upper twin primes by at most the error in Theorem 3 plus an absolute constant. This is an additive estimate valid independently of any conjecture on the frequency of twins.

## 5. Almost every quotient is one or prime

**Theorem 4.** The number of composite values counted with their indices satisfies

$$\#\{2\le n\le X:Q(n)\text{ composite}\}\ll X\frac{(\log\log X)^2}{(\log X)^2}.$$

This concerns all indices, including composite inputs. Take a dyadic interval $X/2<n\le X$ and keep $D,Y$ from §4. For every prime power $b=q^j\le D$ with $q\ge5$, impose $r\equiv-2\pmod b$ and $r\equiv2\pmod3$. The specified class modulo $3b$ is reduced. If there is a prime $5<r\le Y$ in that class, then $b\mid x_r\mid x_{n-1}$. Otherwise call $b$ bad. The Bombieri–Vinogradov argument in §4 applies without change because the moduli $3b$ are distinct and $\varphi(3b)\le3b$. It gives

$$\sum_{b\text{ bad}}\frac1b\ll (\log X)^{-4}.$$

Discard every multiple of any bad $b$, at cost $O(X/(\log X)^4)$. Also discard integers divisible by a prime power $q^j>D$ with $j\ge2$. For $q\le\sqrt D$, count multiples of its least power exceeding $D$, at most $X/D$ per prime. For $q>\sqrt D$, count multiples of $q^2$, at most $X\sum_{m>\sqrt D}m^{-2}$. The total cost is $O(X/\sqrt D)$.

Among the remaining indices, if $q\ge5$ divides $Q(n)$, the full power of $q$ dividing $n$ cannot be at most $D$: that power would have a witness. Thus $q>D$ and its exponent in $n$ is one. Theorem 1 already excludes $3\mid Q(n)$ for sufficiently large $n$. The even quotients occur only at $n=2\cdot4^k$, because $2+Q(n)$ is even precisely when $v_2(x_n)$ increases, by the valuation-block theorem. At each such input $n$ is a power of two and $v_2(x_{n-1})=v_2(n)-1$, so $Q(n)=2$ (including $n=2$ directly).

Consequently every remaining composite quotient requires distinct primes $D<q\le s$ both dividing $n$. Write $n=kqs$. Then $k\le X/D^2=(\log X)^{2B}$ and $q\le\sqrt X$. For fixed $k,q$ with any solutions, $X/(kq)\ge D$, so the elementary prime-counting upper bound gives $O(X/(kq\log X))$ choices for $s$. As in §4 the sum of $1/q$ over the indicated primes is $O(\log\log X/\log X)$, and the sum of $1/k$ up to $(\log X)^{2B}$ is $O(\log\log X)$. Multiplication and dyadic summation prove Theorem 4. In particular the claimed one-or-prime behavior in the OEIS entry holds outside a set of natural density zero. Ruling out every possible composite value remains open here.

## 6. What the result leaves open

For the full conjecture one must exclude even a single exceptional prime with composite $p-2$. If $p-2$ is a product of two comparably large primes, Linnik’s polynomial witness bound can exceed $p-3$ for both factors. The sieve bounds how often this obstruction can arise and gives no contradiction for an individual such $p$.

The companion [Lean proof](LcmValuation.lean) establishes a different part of the picture. In A135507, $v_2(x_n)=2(k+1)$ throughout $2\cdot4^k\le n<2\cdot4^{k+1}$. It also treats every prime divisor of the positive coefficient in the analogous recurrence with $2$ replaced by $c$. Theorems 1–4 above are written proofs using classical analytic number theory. The Lean file checks the valuation-block theorem only.

## Reproducing the checks

The independent integer check can be run with `python check_terms.py 1000000`. It keeps the prime factorization of $x_n$ through successive multipliers and cross-checks the first 1,000 indices against direct LCM arithmetic. Among 78,498 prime inputs through one million it finds 8,168 misses, all upper twins, and zero counterexamples to McEachen’s conjecture. No composite quotient occurs in that range. This finite calculation is separate from the asymptotic proofs.

For Lean, use a mathlib checkout at commit `0df444a360eaa60ab8c11dca51a86af692955474` (Lean 4.33.1), with its Mathlib cache installed. From that checkout run `lake env lean /absolute/path/to/LcmValuation.lean`. Appending `#print axioms LcmRecurrence.valuation_blocks` and `#print axioms LcmRecurrence.a135507_twos` reports only `propext`, `Classical.choice`, and `Quot.sound`.

## Provenance

**Bibliographic correction.** Benoit Cloitre had already proved the exact coefficient-two valuation formula in Proposition 6.5 of *Primes in LCM recurrences*. The companion Lean theorem for A135507 formalizes that known result and the file also proves a general coefficient version. Cloitre’s Theorem 6.16 gives density one for coefficient two under Hypothesis 6.11. Sections 2–5 above argue for an unconditional estimate by using the guaranteed primes congruent to two modulo three. The first posted version of this note omitted this preprint. [Cloitre, §6](https://arxiv.org/abs/2510.18891)

Benoit Cloitre introduced the sequence. Markus Schepke discusses this recurrence and its relation to twin primes in §3.2.2. Serafín Ruiz-Cabello connected a related coefficient-one LCM recurrence to least primes in arithmetic progressions. The proof above combines the coefficient-two witness criterion with a least-prime bound, an upper-bound sieve, and fixed-modulus prime counts. Historical priority for these consequences has not been established. [Schepke](https://primes.recommend.games/schepke_primzahlerzeugende_folgen.pdf) · [Ruiz-Cabello](https://arxiv.org/abs/1504.05041)

Project attribution: Charles Backman (GitHub [Fink692](https://github.com/Fink692)). OpenAI Codex developed the arguments, wrote the note, and checked the accompanying Lean proof at Backman’s direction. This is a research note for independent review.
