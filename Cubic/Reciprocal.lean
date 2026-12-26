/-
  Iulian Robert Andrei · Independent researcher, Bucharest, Romania.
  OpenAI Codex assisted as a research, proof and verification tool.
-/
import Cubic.Curvature

namespace Cubic
open Finset Window
noncomputable section

open Real

/-- The reciprocal phase, evaluated at consecutive integers. -/
def fracPhase (w : ℝ) (i : ℕ) := w/i

variable {X w : ℝ} {a b i : ℕ}

theorem diff2 (w : ℝ) (ip : 0 < (i:ℝ)) :
    step (fracPhase w) (i+1) - step (fracPhase w) i =
      2*w / ((i:ℝ)*(i+1)*(i+2)) := by
  unfold step fracPhase
  push_cast
  field_simp
  ring

theorem diff3 (w : ℝ) (ip : 0 < (i:ℝ)) :
    (step (fracPhase w) (i+1) - step (fracPhase w) i) -
      (step (fracPhase w) (i+1+1) - step (fracPhase w) (i+1)) =
      6*w / ((i:ℝ)*(i+1)*(i+2)*(i+3)) := by
  rw [diff2 w ip,diff2 w (by push_cast; positivity : 0 < ((i+1:ℕ):ℝ))]
  push_cast
  field_simp
  ring

theorem direct_curved (x : 0 < X) (pos : 0 < w)
    (lo : X ≤ a) (hi : (b:ℝ)+2 ≤ 1.01*X) :
    Curved (fracPhase w) a b (√(w/X^3)) := by
  intro i hi'
  obtain ⟨l,r⟩ := mem_Ico.mp hi'
  have l' : X ≤ i := lo.trans (by exact_mod_cast l)
  have r' : (i:ℝ)+2 ≤ 1.01*X := by
    linarith only [hi,show (i:ℝ)<b by exact_mod_cast r]
  have ip := x.trans_le l'
  rw [sq_sqrt (by positivity),diff2 _ ip]
  have h1 : X^3 ≤ (i:ℝ)*(i+1)*(i+2) := by
    rw [show X^3=X*X*X by ring]
    gcongr <;> linarith
  have h2 : (i:ℝ)*(i+1)*(i+2) ≤ 2*X^3 := by
    calc
      _ ≤ (1.01*X)*(1.01*X)*(1.01*X) := by gcongr <;> linarith
      _ ≤ _ := by linarith [show 0<X^3 by positivity]
  constructor
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left h2 pos.le]
  · rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) h1

theorem third_step (x : 0 < X) (pos : 0 < w)
    (lo : X ≤ i) (hi : (i:ℝ)+3 ≤ 1.01*X) :
    let z := step (step (fracPhase w)) i - step (step (fracPhase w)) (i+1)
    5*w/X^4 ≤ z ∧ z ≤ 6*w/X^4 := by
  have ip := x.trans_le lo
  change _ ≤ (step (fracPhase w) (i+1) - step (fracPhase w) i) -
    (step (fracPhase w) (i+1+1) - step (fracPhase w) (i+1)) ∧ _ ≤ _
  dsimp only [step]
  have eq := diff3 w ip
  unfold step at eq
  rw [eq]
  have h1 : X^4 ≤ (i:ℝ)*(i+1)*(i+2)*(i+3) := by
    rw [show X^4=X*X*X*X by ring]
    gcongr <;> linarith
  have h2 : (i:ℝ)*(i+1)*(i+2)*(i+3) ≤ (6/5)*X^4 := by
    calc
      _ ≤ (1.01*X)*(1.01*X)*(1.01*X)*(1.01*X) := by gcongr <;> linarith
      _ ≤ _ := by linarith [show 0<X^4 by positivity]
  constructor
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left h2 pos.le]
  · exact div_le_div_of_nonneg_left (by positivity) (by positivity) h1

theorem shifted_curved {j k : ℕ} (x : 0 < X) (pos : 0 < w)
    (lo : X ≤ a) (hi : (b:ℝ)+k+3 ≤ 1.01*X) (lt : j < k) :
    Curved (fun m => fracPhase w (m+j) - fracPhase w (m+k)) a b
      (√(5*((k-j:ℕ):ℝ)*w/X^4)) := by
  intro m hm
  obtain ⟨l,r⟩ := mem_Ico.mp hm
  let d := step (step (fracPhase w))
  have sub : ∀ i ∈ Ico (m+j) (m+k),
      5*w/X^4 ≤ d i-d (i+1) ∧ d i-d (i+1) ≤ 6*w/X^4 := by
    intro i hi'
    obtain ⟨ml,mu⟩ := mem_Ico.mp hi'
    have h : (i:ℝ) ≤ b+k := by exact_mod_cast (show i ≤ b+k by omega)
    exact third_step x pos (lo.trans (by exact_mod_cast (show a ≤ i by omega))) (by linarith)
  have low := sum_le_sum (s:=Ico (m+j) (m+k)) (fun i h => (sub i h).1)
  have high := sum_le_sum (s:=Ico (m+j) (m+k)) (fun i h => (sub i h).2)
  have tel : ∑ i ∈ Ico (m+j) (m+k), (d i - d (i+1)) = d (m+j) - d (m+k) := by
    rw [← neg_sub (d (m+k)), ← sum_Ico_sub d (by omega : m+j ≤ m+k)]
    simp only [← sum_neg_distrib,neg_sub]
  rw [tel,sum_const, Nat.card_Ico, Nat.add_sub_add_left,nsmul_eq_mul] at low high
  have eq : let g := fun m => fracPhase w (m+j) - fracPhase w (m+k)
            step g (m+1)-step g m = d (m+j)-d (m+k) := by
    simp only [d,step,show ∀ z, m+1+z=m+z+1 by intro z;omega,
      show ∀ z, m+1+1+z=m+z+1+1 by intro z;omega]
    ring
  rw [eq, sq_sqrt (by positivity)]
  have np : 0 ≤ ((k-j:ℕ):ℝ)*w/X^4 := by positivity
  simp only [div_eq_mul_inv] at low high np ⊢
  constructor <;> linarith only [low,high,np]

end
end Cubic
