import Mathlib.Data.Nat.Factorization.Basic

namespace LcmRecurrence

/-- To exclude a composite quotient it suffices to cover prime powers before
their respective deadlines. Only primes actually dividing the quotient matter. -/
theorem prime_or_one_of_coverage (n x : ℕ) (hn : 0 < n)
    (cover : ∀ q : ℕ, q.Prime → q ∣ n / n.gcd x →
      ∀ e : ℕ, q ^ (e + 2) ≤ n → q ^ (e + 1) ∣ x) :
    n / n.gcd x = 1 ∨ (n / n.gcd x).Prime := by
  let g := n.gcd x
  let Q := n / g
  change Q = 1 ∨ Q.Prime
  by_cases hone : Q = 1
  · exact Or.inl hone
  by_cases hprime : Q.Prime
  · exact Or.inr hprime
  let q := Q.minFac
  have hp : q.Prime := Nat.minFac_prime hone
  have hq : q ∣ Q := Nat.minFac_dvd Q
  have hg : 0 < g := Nat.gcd_pos_of_pos_left x hn
  have hgdiv : g ∣ n := Nat.gcd_dvd_left n x
  have hprod : g * Q = n := Nat.mul_div_cancel' hgdiv
  have hpos : 0 < Q := Nat.div_pos (Nat.le_of_dvd hn hgdiv) hg
  let a := g.factorization q
  have ha : q^a ∣ g := (hp.pow_dvd_iff_le_factorization hg.ne').2 le_rfl
  have hbound : q^(a+2) ≤ n := by
    rw [pow_add, ← hprod]
    exact Nat.mul_le_mul (Nat.le_of_dvd hg ha) (Nat.minFac_sq_le_self hpos hprime)
  have hx := cover q hp hq a hbound
  have hnq : q^(a+1) ∣ n := by
    rw [pow_succ, ← hprod]
    exact Nat.mul_dvd_mul ha hq
  have hbig : q^(a+1) ∣ g := Nat.dvd_gcd hnq hx
  have impossible : a+1 ≤ a := (hp.pow_dvd_iff_le_factorization hg.ne').1 hbig
  omega

end LcmRecurrence
