import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

namespace LcmRecurrence

/-- One-based recurrence, with zero unused. -/
def term (c : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => c * term c (n + 1) + Nat.lcm (term c (n + 1)) (n + 2)

private theorem step (c n : ℕ) (hn : 1 ≤ n) :
    term c (n + 1) = term c n * (c + (n + 1) / (term c n).gcd (n + 1)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  change c * term c (n+1) + Nat.lcm (term c (n+1)) (n+2) = _
  rw [Nat.lcm_eq_mul_div, Nat.mul_div_assoc _ (Nat.gcd_dvd_right _ _)]
  simp only [
    Nat.mul_add, Nat.mul_comm c (term c (n + 1))]

private theorem positive {c : ℕ} (hc : 0 < c) {n : ℕ} (hn : 1 ≤ n) : 0 < term c n := by
  induction n, hn using Nat.le_induction with
  | base => exact Nat.zero_lt_one
  | succ n hn ih => rw [step c n hn]; positivity

/-- Below the next power of p, each multiplier is prime to p. -/
private theorem plateau {c p s e : ℕ} (hp : p.Prime) (hc : 0 < c) (hd : p ∣ c)
    (hs : 1 ≤ s) (hv : (term c s).factorization p = e)
    {n : ℕ} (hsn : s ≤ n) (hlt : n < p ^ (e + 1)) : (term c n).factorization p = e := by
  induction n, hsn using Nat.le_induction with
  | base => exact hv
  | succ n hn ih =>
    have vx := ih (by omega)
    have nx := (positive hc (le_trans hs hn)).ne'
    have vn : (n+1).factorization p ≤ e := by
      by_contra! h
      have d := (hp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero n)).2 h
      have lower : p^(e+1) ≤ n+1 := Nat.le_of_dvd (Nat.succ_pos n) d
      omega
    let q := (n+1) / (term c n).gcd (n+1)
    have qv : q.factorization p = 0 := by
      dsimp [q]
      rw [Nat.factorization_div (Nat.gcd_dvd_right _ _), Finsupp.tsub_apply,
        Nat.factorization_gcd nx (Nat.succ_ne_zero n), Finsupp.inf_apply, vx]
      change (n+1).factorization p - min e ((n+1).factorization p) = 0
      omega
    have qpos : 0 < q := Nat.div_pos
      (Nat.le_of_dvd (Nat.succ_pos n) (Nat.gcd_dvd_right _ _))
      (Nat.gcd_pos_of_pos_right _ (Nat.succ_pos n))
    have hnd : ¬ p ∣ c + q := by
      intro h
      have hq := (Nat.dvd_add_iff_right hd).mpr h
      have := (hp.dvd_iff_one_le_factorization qpos.ne').1 hq
      omega
    rw [step c n (by omega)]
    change ((term c n) * (c + q)).factorization p = e
    rw [Nat.factorization_mul nx (by omega), Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hnd, add_zero, vx]

private theorem jump {c p e : ℕ} (hp : p.Prime) (hc : 0 < c)
    (hv : (term c (p^(e+1)-1)).factorization p = e) :
    (term c (p^(e+1))).factorization p = e + (c+p).factorization p := by
  let b := p^(e+1)
  have hb : 1 < b := one_lt_pow₀ hp.one_lt (by omega)
  let x := term c (b-1)
  have hx : x ≠ 0 := (positive hc (by omega : 1 ≤ b-1)).ne'
  have hg : x.gcd b = p^e := by
    apply Nat.dvd_antisymm
    · obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow hp).1 (Nat.gcd_dvd_right x b)
      rw [hj]
      apply pow_dvd_pow
      have h := Nat.gcd_dvd_left x b
      rw [hj] at h
      exact (hp.pow_dvd_iff_le_factorization hx).1 h |> fun hle => hle.trans_eq hv
    · exact Nat.dvd_gcd ((hp.pow_dvd_iff_le_factorization hx).2 hv.ge)
        (pow_dvd_pow p (by omega : e ≤ e+1))
  have hb' : b-1+1 = b := by omega
  have hs := step c (b-1) (by omega)
  rw [hb'] at hs
  change term c b = x * (c + b / x.gcd b) at hs
  have quot : b / p^e = p := by
    dsimp [b]
    rw [pow_succ, Nat.mul_comm, Nat.mul_div_cancel _ (pow_pos hp.pos _)]
  change (term c b).factorization p = _
  rw [hs, hg, quot, Nat.factorization_mul hx (by omega), Finsupp.add_apply, hv]

/-- For every prime divisor p of c, the exponent jumps by h = v_p(c+p)
at exactly the indices p^(1+k*h). -/
theorem valuation_blocks {c p : ℕ} (hp : p.Prime) (hc : 0 < c) (hd : p ∣ c)
    (k n : ℕ) (hlo : p^(1+k*(c+p).factorization p) ≤ n)
    (hhi : n < p^(1+(k+1)*(c+p).factorization p)) :
    (term c n).factorization p = (k+1)*(c+p).factorization p := by
  let h := (c+p).factorization p
  have hh : 1 ≤ h := (hp.dvd_iff_one_le_factorization (by omega : c+p ≠ 0)).1
    (dvd_add hd dvd_rfl)
  have before (j : ℕ) : (term c (p^(j*h+1)-1)).factorization p = j*h := by
    induction j with
    | zero =>
      simp only [zero_mul, zero_add, pow_one]
      apply plateau hp hc hd (s := 1) (e := 0) (by decide) (by simp [term])
      · have := hp.two_le; omega
      · simpa using Nat.sub_lt hp.pos (by decide : 0 < 1)
    | succ j ih =>
      have hj := jump hp hc ih
      rw [← Nat.succ_mul] at hj
      apply plateau hp hc hd (s := p^(j*h+1)) (e := (j+1)*h)
        (Nat.one_le_pow _ _ hp.pos) hj
      · have hl : j*h+1 < (j+1)*h+1 := by rw [Nat.succ_mul]; omega
        have := (pow_lt_pow_right₀ hp.one_lt) hl
        omega
      · exact Nat.sub_lt (pow_pos hp.pos _) (by decide)
  have hj := jump hp hc (before k)
  rw [← Nat.succ_mul] at hj
  apply plateau hp hc hd (Nat.one_le_pow _ _ hp.pos) hj
  · simpa [h, Nat.add_comm 1] using hlo
  · simpa [h, Nat.add_comm 1] using hhi

/-- In A135507, v₂ is constant on [2·4^k, 2·4^(k+1)). -/
theorem a135507_twos (k n : ℕ) (lo : 2 * 4^k ≤ n) (hi : n < 2 * 4^(k+1)) :
    (term 2 n).factorization 2 = 2*(k+1) := by
  have v : (2+2 : ℕ).factorization 2 = 2 := by
    change ((2:ℕ)^2).factorization 2 = 2
    rw [Nat.prime_two.factorization_pow]; simp
  have b (j : ℕ) : (2:ℕ)^(1+j*2) = 2*4^j := by
    rw [Nat.mul_comm j 2, pow_add, pow_mul]
    simp
  apply (valuation_blocks (c := 2) Nat.prime_two (by decide) dvd_rfl k n
    (by simpa [v, b] using lo) (by simpa [v, b] using hi)).trans
  rw [v, Nat.mul_comm]

end LcmRecurrence
