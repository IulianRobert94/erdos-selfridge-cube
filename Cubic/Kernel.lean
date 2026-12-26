/-
  Iulian Robert Andrei · Independent researcher, Bucharest, Romania.
  OpenAI Codex assisted as a research, proof and verification tool.
-/
import Cubic.Phase

namespace Cubic
open Finset Window
noncomputable section

open Real

/-- The nonnegative cosine kernel used for both differencing and localization. -/
def kernel (R : ℕ) (g : ℕ → ℝ) :=
  ∑ i ∈ range R, ∑ j ∈ range R, C (g i - g j)

theorem kernel_ge (R : ℕ) (g : ℕ → ℝ) :
    (∑ i ∈ range R, C (g i))^2 ≤ kernel R g := by
  have eq : kernel R g = (∑ i ∈ range R, C (g i))^2 + (∑ i ∈ range R, S (g i))^2 := by
    unfold kernel
    rw [sq,sq,sum_mul_sum,sum_mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [C, mul_sub, cos_sub]
    rfl
  rw [eq]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem kernel_nonneg (R : ℕ) (g : ℕ → ℝ) : 0 ≤ kernel R g :=
  (sq_nonneg _).trans (kernel_ge R g)

theorem kernel_total {A : Finset ℕ} {R : ℕ} {g : ℕ → ℕ → ℝ} {Y : ℝ}
    (y : 0 ≤ Y)
    (bounds : ∀ i j : ℕ, i < j → j < R → (∑ m ∈ A, C (g m i - g m j)) ≤ Y) :
    (∑ m ∈ A, kernel R (g m)) ≤ R*(A.card+R*Y) := by
  have row : ∀ i ∈ range R, (∑ m ∈ A, ∑ j ∈ range R, C (g m i - g m j)) ≤
      (A.card:ℝ)+R*Y := by
    intro i hi
    rw [sum_comm]
    have b : ∀ j ∈ range R, (∑ m ∈ A, C (g m i - g m j)) ≤
        (if i=j then (A.card:ℝ) else 0)+Y := by
      intro j hj
      split_ifs with h
      · subst j
        simpa [C] using (le_add_of_nonneg_right y : (A.card:ℝ) ≤ A.card+Y)
      rw [zero_add]
      rcases lt_or_gt_of_ne h with h|h
      · exact bounds i j h (mem_range.mp hj)
      refine le_trans (le_of_eq ?_) (bounds j i h (mem_range.mp hi))
      refine sum_congr rfl fun m _ => ?_
      rw [← neg_sub, C, mul_neg, cos_neg]
      rfl
    refine (sum_le_sum b).trans ?_
    rw [sum_add_distrib,sum_ite_eq_of_mem _ _ (fun _ => (A.card:ℝ)) hi]
    simp
  unfold kernel
  rw [sum_comm]
  exact (sum_le_sum row).trans (by simp [mul_add])

theorem shift_loss {m n : ℕ} (f : ℕ → ℝ) (mn : m ≤ n) (d : ℕ) :
    (∑ i ∈ Ico m n, C (f i)) - 2*d ≤ ∑ i ∈ Ico m n, C (f (i+d)) := by
  have lo : -(d:ℝ) ≤ (∑ i ∈ range d, C (f (n+i))) := by
    have h := sum_le_sum (s:=range d) (fun i _ =>
      show (-1:ℝ) ≤ C (f (n+i)) from (abs_le.mp (abs_cos_le_one _)).1)
    simpa using h
  have hi : (∑ i ∈ range d, C (f (m+i))) ≤ (d:ℝ) := by
    simpa using sum_le_sum (s:=range d) (fun i _ => show C (f (m+i)) ≤ 1 from cos_le_one _)
  rw [sum_Ico_add' (fun i => C (f i)),sum_Ico_eq_sub _ mn,
    sum_Ico_eq_sub _ (Nat.add_le_add_right mn d),sum_range_add,sum_range_add _ m d]
  linarith only [lo,hi]

theorem shift_test {m n D : ℕ} (f : ℕ → ℝ) {Y B : ℝ} (mn : m ≤ n)
    (b : 0 ≤ B) (d : 0 < D) (y : 0 ≤ Y)
    (cut : ((n-m:ℕ):ℝ)*((n-m:ℕ)+D*Y) ≤ D*B^2)
    (bounds : ∀ i j : ℕ, i < j → j < D →
      (∑ a ∈ Ico m n, C (f (a+32*i) - f (a+32*j))) ≤ Y) :
    (∑ a ∈ Ico m n, C (f a)) ≤ B+64*D := by
  let g (a i : ℕ) := f (a+32*i)
  let A := Ico m n
  let z (a : ℕ) := ∑ i ∈ range D, C (g a i)
  have total : (∑ a ∈ A, z a ^ 2) ≤ D*(A.card+D*Y) := by
    exact (sum_le_sum (fun a _ => kernel_ge D (g a))).trans (kernel_total y bounds)
  have cs : (∑ a ∈ A, z a)^2 ≤ A.card * ∑ a ∈ A, z a^2 := by
    simpa using sum_mul_sq_le_sq_mul_sq A (fun _ => (1:ℝ)) z
  have card : A.card=n-m := Nat.card_Ico m n
  rw [← card] at cut
  have up : (∑ a ∈ A, z a) ≤ (D:ℝ)*B := by
    apply le_of_sq_le_sq _ (by positivity)
    refine cs.trans ((mul_le_mul_of_nonneg_left total (by positivity)).trans ?_)
    linarith only [mul_le_mul_of_nonneg_left cut (Nat.cast_nonneg D : (0:ℝ) ≤ D)]
  have loss : (D:ℝ)*((∑ a ∈ A, C (f a)) - 64*D) ≤ ∑ a ∈ A, z a := by
    unfold z
    rw [sum_comm]
    have h : ∀ i ∈ range D, (∑ a ∈ A, C (f a)) - 64*D ≤ ∑ a ∈ A, C (g a i) := by
      intro i hi
      have l : (i:ℝ) < D := by exact_mod_cast mem_range.mp hi
      refine le_trans ?_ (shift_loss f mn (32*i))
      unfold A
      push_cast
      linarith only [l]
    simpa only [sum_const, nsmul_eq_mul,card_range] using sum_le_sum h
  exact sub_le_iff_le_add.mp (le_of_mul_le_mul_left (loss.trans up) (by positivity))

end
end Cubic
