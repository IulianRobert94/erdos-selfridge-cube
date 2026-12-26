/-
  Iulian Robert Andrei · Independent researcher, Bucharest, Romania.
  OpenAI Codex assisted as a research, proof and verification tool.
-/
import Window.Final

namespace Cubic
open Finset Window
noncomputable section

/-- The higher-digit iteration of Lucas' criterion. -/
theorem digits {p n k m : ℕ} (hp : Nat.Prime p) (hk : k < p^m)
    (test : ∀ i < m, k / p^i % p ≤ n / p^i % p) : ¬p ∣ n.choose k := by
  induction m generalizing n k with
  | zero =>
    have : k = 0 := by simpa using hk
    simpa [this] using hp.not_dvd_one
  | succ m ih =>
    have : Fact p.Prime := ⟨hp⟩
    have hc := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n:=n) (k:=k) (p:=p)
    rw [hc.dvd_iff (dvd_refl p)]
    intro d
    rcases hp.dvd_mul.mp d with h | h
    · exact ndvd_digit hp (by simpa using test 0 (Nat.zero_lt_succ m)) (Nat.mod_lt n hp.pos) h
    · apply ih (k:=k/p) (n:=n/p) _ _ h
      · rw [Nat.div_lt_iff_lt_mul hp.pos, ← pow_succ]
        exact hk
      · intro i hi
        rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← pow_succ']
        exact test _ (Nat.succ_lt_succ hi)

set_option maxHeartbeats 1500000 in
theorem fails_at_35 : Good 35 37619 := by
  have check : ∀ p ∈ Icc 2 35, Nat.Prime p →
      35 < p^6 ∧ ∀ i ∈ range 6, 35 / p^i % p ≤ 37619 / p^i % p := by
    decide +kernel
  intro p hp le
  obtain ⟨a,b⟩ := check p (mem_Icc.mpr ⟨hp.two_le,le⟩) hp
  exact digits hp a (fun i hi => b i (mem_range.mpr hi))

set_option maxHeartbeats 1500000 in
theorem fails_at_286 :
    ¬∃ p : ℕ, Nat.Prime p ∧ 286 < 2*p ∧ p ≤ 286 ∧ p ∣ Nat.choose 15018454 286 := by
  have check : ∀ p ∈ Icc 144 286, Nat.Prime p →
      286 < p^2 ∧ ∀ i ∈ range 2, 286 / p^i % p ≤ 15018454 / p^i % p := by
    decide +kernel
  rintro ⟨p,hp,l,u,d⟩
  obtain ⟨a,b⟩ := check p (mem_Icc.mpr ⟨by omega,u⟩) hp
  exact digits hp a (fun i hi => b i (mem_range.mpr hi)) d

end
end Cubic
