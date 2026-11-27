# A finite proof through ten quadrillion and a bound beyond it

**Charles Backman · AI-assisted research note**

Use the input convention of the [main note](README.md): $Q(n)=n/\gcd(n,x_{n-1})$, with $n\ge2$. The computation below proves that $Q(n)$ is either one or prime for **every** $2\le n\le 10^{16}$. It also excludes every upper twin prime other than seven as a divisor of any of those terms. The bounds count recurrence inputs; the corresponding OEIS index is $n-1$.

## Why a finite list of witnesses suffices

Put $N=10^{16}$. For each odd prime $q$ and each $j\ge1$ with $q^{j+1}\le N$, it suffices to establish

$$q^j\mid x_{q^{j+1}-1}.\tag{A}$$

Indeed, fix an input $n\le N$, set $g=\gcd(n,x_{n-1})$, and suppose $Q=n/g$ is composite. Even terms equal two by the valuation theorem in the main note, so $Q$ is odd. Put $q$ equal to its smallest prime divisor and $a=v_q(g)$. Then $Q\ge q^2$, hence $n=gQ\ge q^{a+2}$. By (A) and persistence of divisibility, $q^{a+1}\mid x_{n-1}$. Also $q^{a+1}\mid n$ since $q\mid Q$. This contradicts $v_q(g)=a$. The [Lean lemma](PrimeOrOne.lean) gives this argument for arbitrary positive $n$ and arbitrary prior term $x$.

For $q\ge5$, use distinct primes $r>q$ with $r\equiv2\pmod3$ and $q\mid r+2$. At each such prime $Q(r)=r$ by §1 of the main note, so its multiplier contributes another factor $q$. Find the first such witness before $q^2$, the second before $q^3$, and so on. This proves (A). In particular primes above $10^8$ require no search. For $q=3$ the verifier uses the original recurrence with exact integers and tests each divisibility deadline directly; all required powers are present by input 39.

**Upper twin primes.** Suppose $q$ and $q-2$ are prime, $q\ne7$. For $q>7$ the lower twin $q-2$ is a prime greater than five congruent to two modulo three. Hence $q\mid x_{q-2}$. For $q=5$ use $x_3=20$. This first copy is additional to all the computed witnesses, which have $r>q$. If $q^e\mid n$, $q\le n\le N$, one copy is therefore present before $q$, and the other $e-1$ are present strictly before $q^e$ by the same deadlines. Consequently $q$ cannot divide $Q(n)$ anywhere in the certified range. This also covers $q>10^8$, for which only the first copy is needed. At seven, $Q(7)=7$.

**Prime inputs.** If $5\le p\le N+2$ is prime and $p-2$ is composite, $Q(p-2)$ cannot equal $p-2$ by the finite result. By criterion (1) of the main note, $Q(p)=p$. This verifies McEachen’s prime-input conjecture on this interval (and the inputs two and three are direct).

There is also an unbounded consequence. For a prime $p$ with $p-2$ composite, let $q$ be its least prime factor, so $q^2\le p-2$. If $q\le10^8$, then (A) with $j=1$ supplies $q\mid x_{q^2-1}\mid x_{p-3}$ for odd $q$. Therefore (1) proves $Q(p)=p$, regardless of the size of $p$. The only even prime input is handled directly. Every possible exception with $p-2$ composite has **all** prime factors of $p-2$ above one hundred million.

## Reproduction

Build [check_prime_or_one.cpp](check_prime_or_one.cpp) with a C++17 compiler and Boost headers. For example:

```sh
g++ -O3 -std=c++17 check_prime_or_one.cpp -o check_prime_or_one
./check_prime_or_one
```

The verifier checked **5,761,453** primes from five through $10^8$, meeting **5,782,383** prime-power deadlines for those primes. The largest witness was **59,871,068,051**. Every primality decision used a sieve or exhaustive trial division. No probable-prime test is used. The largest multiplier $k$ in $r=kq-2$ was 607; reaching the implementation cap without a witness terminates with an error. The logic turning the deadlines into a conclusion and the C++ calculation establishing the deadlines are separate checks.

## Complete lifetime counts for 3,568 odd primes

For every odd prime $q\le33333$, the [table](odd-prime-counts.csv) gives its **total** number of appearances in the infinite quotient sequence and the last recurrence input producing it. A blank last input means it never appears. For example, 3 occurs exactly once, 7 occurs six times (last at input 42), and 11 occurs four times (last at 44). Exactly 514 of these primes never appear. They are the upper members of twin pairs, with seven excepted. The largest last input in the table is 2,077,482 for the prime 31,477.

There are three ranges to check.

1. **Through ten million.** The [counting program](odd_prime_counts.py) computes the quotient exactly by maintaining the prime factorization of $x_n$. For each listed prime it records every occurrence. At the end it checks $q^{1+v_q(x_{10^7})}>10^{16}$. Thus enough copies of $q$ have already accumulated to cancel the entire power of $q$ in any input from $10^7+1$ through $10^{16}$.
2. **A reserve at $N=10^{16}$.** For each $5\le q\le33333$ the C++ verifier finds 128 distinct witness primes below $N$ in the class $r\equiv2\pmod3$, $r\equiv-2\pmod q$. For $q=3$, use the class $7\pmod{15}$: at any such prime $r\ge7$, five divides both $r-2$ and $x_{r-3}$ since $x_3=20$. Criterion (1) gives $Q(r)=r$, and $3\mid r+2$. Thus in every case $q^{128}\mid x_N$. This is a lower bound, so these witnesses may overlap the direct count.
3. **Every later input.** Write $y=n-1\ge N$. Use modulus $d=3q$ for $q\ge5$ and $d=15$ for $q=3$, with the reduced witness class just specified. Put $F=\varphi(d)$. Theorem 1.2 of Bennett, Martin, O’Bryant and Rechnitzer gives $|\theta(y;d,a)-y/F|<y/(160\log y)$ for $d\le10^5$ in this range, where $\theta$ sums the logarithms of the primes in the class. [Explicit bounds for primes in arithmetic progressions](https://arxiv.org/abs/1802.00085)

If $\log y\ge F/80$, the class contains at least $y/(2F\log y)$ primes through $y$. Discount at most three primes $\le5$. The remainder exceeds $\log_2(y+1)$ for all $y\ge10^{16}$: use $F\le66664$, $\log(y+1)\le2\log y$ and the increasing function $y/(\log y)^2$. These witnesses supply at least $v_q(n)$ copies before input $n$.

If $\log y<F/80$, the 128 copies already present suffice. For $q<1024$, $F/80<26<128\log q-1$. For $1024\le q\le33333$, $F/80\le66664/80<128\log(1024)-1$. In either case $n=y+1<q^{128}$. This exhausts the inputs and proves the counts. To regenerate the table, run `python odd_prime_counts.py odd-prime-counts.csv` alongside the two other checks. These arguments use an explicit estimate with its numerical threshold; an unspecified eventual bound alone would leave a gap.

## A pointwise bound on all sufficiently late terms

**Theorem.** There is an absolute constant $K$ such that every occurrence of an odd prime divisor $q\mid Q(n)$ has $n<Kq^5$. Consequently for every sufficiently large input, $Q(n)$ is a product of at most five primes counted with multiplicity (including the empty product, one).

Fix $q\ge5$ prime and write $t=\log_q n$. Choose the smallest power of two $M$ with $M\ge 4(\lceil t\rceil+3)$. For each odd residue $u$ modulo $M$, specify a residue class by

$$r\equiv u\pmod M,\qquad r\equiv2\pmod3,\qquad r\equiv-2\pmod q.$$

The three moduli are coprime and every class is reduced. Xylouris’s 2018 admissible Linnik exponent $5$ puts a prime in each such class below $C(3qM)^5\le C' q^5(1+t)^5$. These primes are distinct because their residues modulo $M$ differ. Discarding primes at most five leaves more than $t$ witnesses. Write $w=n/q^5$. For $w\ge1$, $t=5+\log_q w\le5+\log_5 w$. Choose an absolute $K$ so large that $C'(6+\log_5 w)^5<w$ for every $w\ge K$. All the witnesses then occur strictly before $n$. Each contributes a factor $q$, so $v_q(x_{n-1})\ge v_q(n)$ and $q$ cannot divide $Q(n)$. For three, enlarge $K$ using the already proved finite last input. [Xylouris, 2018](https://doi.org/10.22405/2226-8383-2018-19-3-80-94)

For $n>K^6$, any odd prime divisor therefore exceeds $n^{1/6}$. Six such factors, allowing repetition, would give $Q(n)>n$, which is impossible because $Q(n)\mid n$. The only even quotient is two. This is an all-input bound beyond an unspecified threshold. The finite computation does not identify that threshold or bridge the two bounds.

## Relation to Cloitre’s paper and the remaining difficulty

Cloitre’s Theorem 6.16 gives density one for this coefficient-two recurrence **under** his prime-input Hypothesis 6.11. The main note gives a written argument for this density conclusion using the guaranteed witness primes $r\equiv2\pmod3$, without assuming Hypothesis 6.11. His Proposition 6.5 also treats the even terms, and §6.4 discusses upper-twin exclusion. This preprint was missing from the first version of our bibliography. [Cloitre, *Primes in LCM recurrences: a density theorem via companion sieves*, §6](https://arxiv.org/abs/2510.18891)

The first deadline in (A) asks for a factor $q$ strictly before input $q^2$. A polynomial least-prime bound with exponent five does not give a witness by that deadline for every prime $q$. The finite verifier resolves that problem over a specified range. Neither it nor the five-factor theorem excludes every later composite.

If a composite quotient exists, its **first** input $n$ must be a prime power or a product of two distinct prime powers. Pick two prime factors of $Q(n)$, counting repetitions. Form $m$ from the full powers in $n$ of just the selected primes. Then $m\mid n$, and $x_{m-1}\mid x_{n-1}$. For each selected prime, the exponent in $Q(m)$ is at least its exponent in $Q(n)$, because its exponent in the numerator is unchanged and the earlier denominator contains no additional copies. Thus $Q(m)$ is already composite, forcing $m=n$ by minimality. The bounds above give $n>10^{16}$ and each selected prime exceeds 33,333.

OpenAI Codex developed the arguments and verifier at Charles Backman’s direction. Historical priority and independent mathematical review remain unverified.
