/-
  Iulian Robert Andrei · Independent researcher, Bucharest, Romania.
  OpenAI Codex assisted as a research, proof and verification tool.
-/
import Window.Final
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
A real form of the first derivative test. Only the first differences
of the phase at integer arguments enter the statement.
-/

namespace Cubic
open Finset Window
noncomputable section

open Real

def C (x : ℝ) := cos (2*π*x)
def S (x : ℝ) := sin (2*π*x)
def weight (x : ℝ) := cos (π*x) / sin (π*x)
def V (x w : ℝ) := w*(S x-1) - C x
def step (f : ℕ → ℝ) (i : ℕ) := f (i+1)-f i

theorem sin_lower {t x : ℝ} (p : 0 < t) (l : t ≤ x) (h : x ≤ 1-t) :
    2*t ≤ sin (π*x) := by
  have aux : ∀ y : ℝ, t ≤ y → 2*y ≤ 1 → 2*t ≤ sin (π*y) := by
    intro y hy hi
    have := Real.le_sin_mul (by linarith : 0 ≤ 2*y) hi
    rw [show π/2*(2*y)=π*y by ring] at this
    exact le_trans (by linarith) this
  rcases le_total (2*x) 1 with a|a
  · exact aux x l a
  · rw [← Real.sin_pi_sub, ← mul_one_sub]
    exact aux (1-x) (by linarith) (by linarith)

theorem weight_mono {t x y : ℝ} (p : 0 < t)
    (l : t ≤ x) (xy : x ≤ y) (h : y ≤ 1-t) : weight y ≤ weight x := by
  have sp {r : ℝ} (h : 2*t ≤ r) : 0 < r := lt_of_lt_of_le (by positivity : 0 < 2*t) h
  unfold weight
  rw [div_le_div_iff₀ (sp (sin_lower p (l.trans xy) h))
    (sp (sin_lower p l (xy.trans h)))]
  have g : 0 ≤ sin (π*(y-x)) :=
    sin_nonneg_of_nonneg_of_le_pi (mul_nonneg pi_pos.le (sub_nonneg.mpr xy))
      (by nlinarith [pi_pos])
  rw [mul_sub,sin_sub] at g
  linarith

theorem V_bound {t y : ℝ} (p : 0 < t) (l : t ≤ y) (h : y ≤ 1-t) (x : ℝ) :
    |V x (weight y)| ≤ 1/t+1 := by
  have low := sin_lower p l h
  have high : |weight y| ≤ 1/(2*t) := by
    rw [weight,abs_div,abs_of_pos (by linarith : 0 < sin (π*y))]
    exact div_le_div₀ zero_le_one (abs_cos_le_one _) (by positivity) low
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  have hx : |S x-1| ≤ 2 := by
    unfold S
    rw [abs_le]
    constructor <;> linarith only [(abs_le.mp (abs_sin_le_one (2*π*x))).1,
      (abs_le.mp (abs_sin_le_one (2*π*x))).2]
  have hy := mul_le_mul high hx (abs_nonneg _) (by positivity)
  have he : 1/(2*t)*2=1/t := by field_simp
  rw [he] at hy
  exact add_le_add hy (abs_cos_le_one _)

theorem trig_step (x y : ℝ) (a : ℤ)
    (p : 0 < y-x-a) (h : y-x-a < 1) :
    2*C x = V y (weight (y-x-a)) - V x (weight (y-x-a)) := by
  let z := π*(y-x-a)
  have hz : sin z ≠ 0 :=
    (sin_pos_of_pos_of_lt_pi (mul_pos pi_pos p)
      (by nlinarith [pi_pos])).ne'
  have e : 2*π*y=2*π*x+2*z+(a:ℝ)*(2*π) := by unfold z; ring
  unfold V weight C S
  rw [e,sin_add_int_mul_two_pi,cos_add_int_mul_two_pi,
    sin_add, cos_add, sin_two_mul z, cos_two_mul z]
  change _ = (cos z / sin z) * _ - _ - (cos z / sin z * _ - _)
  field_simp
  linear_combination -2 * cos z * sin (2*π*x) * sin_sq_add_cos_sq z

theorem first_test {f : ℕ → ℝ} {a b : ℕ} {u : ℤ} {t : ℝ}
    (p : 0 < t) (ab : a ≤ b)
    (mono : ∀ i ∈ Ico a b, step f i ≤ step f (i+1))
    (band : ∀ i ∈ Icc a b, t ≤ step f i-u ∧ step f i-u ≤ 1-t) :
    (∑ i ∈ Icc a b, C (f i)) ≤ 1/t + 1 := by
  let w (i : ℕ) := weight (step f i-u)
  let v (i : ℕ) := V (f i) (w i)
  have local_step : ∀ i ∈ Icc a b, 2*C (f i) = V (f (i+1)) (w i)-v i := by
    intro i hi
    obtain ⟨hl,hh⟩ := band i hi
    exact trig_step _ _ u (p.trans_le hl) (hh.trans_lt (by linarith))
  have g : ∀ i ∈ Ico a b, 2*C (f i) ≤ v (i+1)-v i := by
    intro i hi
    obtain ⟨l,h⟩ := mem_Ico.mp hi
    have xl := (band i (mem_Icc.mpr ⟨l,h.le⟩)).1
    have yh := (band (i+1) (mem_Icc.mpr ⟨by omega,h⟩)).2
    have m : w (i+1) ≤ w i := weight_mono p xl (sub_le_sub_right (mono _ hi) (u:ℝ)) yh
    rw [local_step i (mem_Icc.mpr ⟨l,h.le⟩)]
    unfold v V
    have l' : S (f (i+1)) - 1 ≤ 0 := sub_nonpos.mpr (sin_le_one _)
    linarith only [mul_le_mul_of_nonpos_right m l']
  have total := sum_le_sum g
  rw [sum_Ico_sub v ab, ← mul_sum] at total
  have ha := band a (mem_Icc.mpr ⟨le_rfl,ab⟩)
  have hb := band b (mem_Icc.mpr ⟨ab,le_rfl⟩)
  have va : -(1/t+1) ≤ v a := (abs_le.mp (V_bound p ha.1 ha.2 _)).1
  have vb : V (f (b+1)) (w b) ≤ 1/t+1 := (abs_le.mp (V_bound p hb.1 hb.2 _)).2
  rw [← insert_right_Ico ab, sum_insert (by simp)]
  linarith only [total, va, vb, local_step b (mem_Icc.mpr ⟨ab,le_rfl⟩)]

end
end Cubic
