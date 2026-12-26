/-
  Iulian Robert Andrei · Independent researcher, Bucharest, Romania.
  OpenAI Codex assisted as a research, proof and verification tool.
-/
import Window.Final
/-!
A finite row is a list of four primes, four positive coefficients and
two bounds, entirely in natural numbers. The proof uses the equality
of the alternating weight sums and the cleared partial fractions.
-/

namespace Cubic
open Finset Window
noncomputable section

theorem scaled_error {n k t s u : ℕ} (ht : Top k t) (miss : ¬Hit k n)
    (hu : 2*u ≤ k) (hs : t ≤ s) :
    0 < (s:ℝ) * ((Q n t : ℝ) - (n:ℝ)/t) ∧
    (s:ℝ) * ((Q n t : ℝ) - (n:ℝ)/t) ≤ 2*((s-u:ℕ):ℝ) := by
  obtain ⟨hl,hh⟩ := strip ht miss
  have t0 : 0 < (t:ℝ) := by exact_mod_cast ht.1.pos
  have sub : u ≤ s := by have := ht.2.1; omega
  have st : (t:ℝ) ≤ s := by exact_mod_cast hs
  have hk : 2*(u:ℝ) ≤ k := by exact_mod_cast hu
  refine ⟨mul_pos (t0.trans_le st) hl, ?_⟩
  rw [Nat.cast_sub sub]
  refine (mul_le_mul_of_nonneg_left hh (t0.trans_le st).le).trans ?_
  rw [← mul_div_assoc, div_le_iff₀ t0]
  linarith only [mul_le_mul_of_nonneg_left hk (t0.trans_le st).le,
    mul_le_mul_of_nonneg_left st (Nat.cast_nonneg u : (0:ℝ) ≤ u)]

def Row (k n u p q r s a b c d f j : ℕ) : Prop :=
  2*u ≤ k ∧ Top k p ∧ Top k q ∧ Top k r ∧ Top k s ∧ p ≤ s ∧ q ≤ s ∧ r ≤ s ∧
  0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ a+c = b+d ∧
  a*q*r*s+c*p*q*s = f+b*p*r*s+d*p*q*r ∧
  j*(p*q*r*s) + 2*(s-u)*(a+c)*p*q*r ≤ n*f ∧
  n*f + 2*(s-u)*(a+c)*p*q*r ≤ (j+1)*(p*q*r*s)

theorem weighted {a c x y w : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hx : 0 < x ∧ x ≤ w) (hy : 0 < y ∧ y ≤ w) :
    0 < a*x+c*y ∧ a*x+c*y ≤ w*(a+c) := by
  exact ⟨add_pos (mul_pos ha hx.1) (mul_pos hc hy.1),
    by linarith only [mul_le_mul_of_nonneg_left hx.2 ha.le,
      mul_le_mul_of_nonneg_left hy.2 hc.le]⟩

set_option maxHeartbeats 1500000 in
theorem hit_of_row {n k u p q r s a b c d f j : ℕ}
    (row : Row k n u p q r s a b c d f j) : Hit k n := by
  obtain ⟨hu,hp,hq,hr,hs,ps,qs,rs,ha,hb,hc,hd,bal,ident,lo,hi⟩ := row
  by_contra miss
  have p0 : 0 < (p:ℝ) := by exact_mod_cast hp.1.pos
  have q0 : 0 < (q:ℝ) := by exact_mod_cast hq.1.pos
  have r0 : 0 < (r:ℝ) := by exact_mod_cast hr.1.pos
  have s0 : 0 < (s:ℝ) := by exact_mod_cast hs.1.pos
  have hpos := weighted (show 0 < (a:ℝ) by exact_mod_cast ha)
    (show 0 < (c:ℝ) by exact_mod_cast hc)
    (scaled_error hp miss hu ps) (scaled_error hr miss hu rs)
  have hneg := weighted (show 0 < (b:ℝ) by exact_mod_cast hb)
    (show 0 < (d:ℝ) by exact_mod_cast hd)
    (scaled_error hq miss hu qs) (scaled_error hs miss hu (le_refl s))
  have bal' : (b:ℝ)+d=a+c := by exact_mod_cast bal.symm
  rw [bal'] at hneg
  let z : ℤ := a*Q n p-b*Q n q+c*Q n r-d*Q n s
  let P := (p:ℝ)*q*r*s
  let M := 2*((s-u:ℕ):ℝ)*(a+c)*p*q*r
  have ip : (a:ℝ)*q*r*s+c*p*q*s=(f:ℝ)+b*p*r*s+d*p*q*r := by
    exact_mod_cast ident
  have hQ : 0 < (p:ℝ)*q*r := by positivity
  have hP : 0 < P := mul_pos hQ s0
  have lower : (j:ℝ)*P+M ≤ n*f := by unfold P M; exact_mod_cast lo
  have upper : (n:ℝ)*f+M ≤ (j+1)*P := by unfold P M; exact_mod_cast hi
  have identity :
      ((a:ℝ)*(s*((Q n p:ℝ)-n/p)) + c*(s*((Q n r:ℝ)-n/r)) -
       (b*(s*((Q n q:ℝ)-n/q)) + d*(s*((Q n s:ℝ)-n/s)))) * (p*q*r) =
      (z:ℝ)*P - n*f := by
    unfold z P
    push_cast
    field_simp
    linear_combination - (n:ℝ) * ip
  have bound : -M < (z:ℝ)*P-n*f ∧ (z:ℝ)*P-n*f < M := by
    rw [← identity]
    unfold M
    constructor
    · linarith only [mul_le_mul_of_nonneg_right hneg.2 hQ.le, mul_pos hpos.1 hQ]
    · linarith only [mul_le_mul_of_nonneg_right hpos.2 hQ.le, mul_pos hneg.1 hQ]
  apply no_integer (m:=z-(j:ℤ))
  · rw [Int.cast_sub,Int.cast_natCast,sub_pos]
    apply lt_of_mul_lt_mul_right _ hP.le
    linarith only [lower,bound.1]
  · rw [Int.cast_sub,Int.cast_natCast,sub_lt_iff_lt_add]
    apply lt_of_mul_lt_mul_right _ hP.le
    linarith only [upper,bound.2]

end
end Cubic
