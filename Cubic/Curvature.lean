/-
  Iulian Robert Andrei · Independent researcher, Bucharest, Romania.
  OpenAI Codex assisted as a research, proof and verification tool.
-/
import Cubic.Phase

namespace Cubic
open Finset Window
noncomputable section

open Real

/-- Consecutive first differences are separated by a quantity in
the closed interval from t squared to twice t squared. -/
def Curved (f : ℕ → ℝ) (m n : ℕ) (t : ℝ) : Prop :=
  ∀ i ∈ Ico m n, t^2 ≤ step f (i+1)-step f i ∧
    step f (i+1)-step f i ≤ 2*t^2

variable {m n : ℕ} {t : ℝ} {f : ℕ → ℝ}

theorem curved_bounds (h : Curved f m n t) {i j : ℕ}
    (l : m ≤ i) (a : i ≤ j) (b : j ≤ n) :
    (j-i:ℕ)*t^2 ≤ step f j-step f i ∧
    step f j-step f i ≤ 2*(j-i:ℕ)*t^2 := by
  induction j, a using Nat.le_induction with
  | base => simp
  | succ k a ih =>
    obtain ⟨hl,hh⟩ := h k (mem_Ico.mpr ⟨by omega,b⟩)
    obtain ⟨il,iu⟩ := ih (by omega)
    rw [show k.succ-i=k-i+1 by omega]
    push_cast
    constructor <;> linarith only [il,iu,hl,hh]

theorem curved_mono (h : Curved f m n t) {i j : ℕ}
    (l : m ≤ i) (a : i ≤ j) (b : j ≤ n) :
    step f i ≤ step f j :=
  sub_nonneg.mp ((by positivity : (0:ℝ) ≤ (j-i:ℕ)*t^2).trans (curved_bounds h l a b).1)

theorem short_band (h : Curved f m n t) (p : 0 < t)
    {A : Finset ℕ} {x : ℝ}
    (bnd : ∀ i ∈ A, i ∈ Ico m n ∧ x ≤ step f i ∧ step f i ≤ x+t) :
    (∑ i ∈ A, C (f i)) ≤ 1/t+1 := by
  rcases A.eq_empty_or_nonempty with rfl|e
  · simp only [sum_empty]; positivity
  let a := A.min' e
  let b := A.max' e
  have ea : a ∈ A := A.min'_mem e
  have eb : b ∈ A := A.max'_mem e
  have ab : a ≤ b := A.min'_le _ eb
  obtain ⟨ha,la,_⟩ := bnd a ea
  obtain ⟨hb,_,ub⟩ := bnd b eb
  have diff := (curved_bounds h (mem_Ico.mp ha).1 ab (mem_Ico.mp hb).2.le).1
  have diff' : ((b-a:ℕ):ℝ) ≤ 1/t := by
    rw [le_div_iff₀ p]
    apply le_of_mul_le_mul_right _ p
    linarith only [diff,ub,la]
  have sub : A ⊆ Icc a b :=
    fun i hi => mem_Icc.mpr ⟨A.min'_le i hi,A.le_max' i hi⟩
  have card : A.card ≤ b-a+1 := by
    have := card_le_card sub
    rw [Nat.card_Icc] at this
    omega
  calc
    _ ≤ ∑ _i ∈ A, (1:ℝ) := sum_le_sum (fun _ _ => cos_le_one _)
    _ = ↑A.card := by simp
    _ ≤ ((b-a:ℕ):ℝ)+1 := by exact_mod_cast card
    _ ≤ _ := by linarith only [diff']

theorem regular_band (h : Curved f m n t) (p : 0 < t)
    {A : Finset ℕ} {u : ℤ}
    (bnd : ∀ i, i ∈ A ↔ i ∈ Ico m n ∧ t ≤ step f i-u ∧ step f i-u ≤ 1-t) :
    (∑ i ∈ A, C (f i)) ≤ 1/t+1 := by
  rcases A.eq_empty_or_nonempty with rfl|e
  · simp only [sum_empty]; positivity
  let a := A.min' e
  let b := A.max' e
  have ea : a ∈ A := A.min'_mem e
  have eb : b ∈ A := A.max'_mem e
  have ab : a ≤ b := A.min'_le _ eb
  obtain ⟨ha,la,_⟩ := (bnd a).mp ea
  obtain ⟨hb,_,ub⟩ := (bnd b).mp eb
  have ma := (mem_Ico.mp ha).1
  have bn := (mem_Ico.mp hb).2
  have good : ∀ i ∈ Icc a b, t ≤ step f i-u ∧ step f i-u ≤ 1-t := by
    intro i hi
    obtain ⟨l,r⟩ := mem_Icc.mp hi
    exact ⟨la.trans (sub_le_sub_right (curved_mono h ma l (by omega)) _),
      (sub_le_sub_right (curved_mono h (by omega) r bn.le) _).trans ub⟩
  have eq : A = Icc a b := by
    apply Subset.antisymm
    · exact fun i hi => mem_Icc.mpr ⟨A.min'_le i hi,A.le_max' i hi⟩
    · intro i hi
      obtain ⟨l,r⟩ := mem_Icc.mp hi
      exact (bnd _).mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,good i hi⟩
  have mono : ∀ i ∈ Ico a b, step f i ≤ step f (i+1) := by
    intro i hi
    obtain ⟨l,r⟩ := mem_Ico.mp hi
    exact curved_mono h (by omega) (by omega) (by omega)
  exact (congrArg (fun A : Finset ℕ => A.sum (fun i => C (f i))) eq).le.trans
    (first_test p ab mono good)

theorem one_floor (h : Curved f m n t) (p : 0 < t) (u : ℤ) :
    (∑ i ∈ Ico m n with ⌊step f i⌋ = u, C (f i)) ≤ 3*(1/t+1) := by
  let A := (Ico m n).filter (fun i => ⌊step f i⌋ = u)
  let B := A.filter (fun i => ¬step f i-u < t)
  have cond : ∀ i ∈ A, i ∈ Ico m n ∧ u ≤ step f i ∧ step f i < u+1 := by
    intro i hi
    obtain ⟨hi,e⟩ := mem_filter.mp hi
    rw [← e]
    exact ⟨hi,Int.floor_le _,Int.lt_floor_add_one _⟩
  have low : (∑ i ∈ A with step f i-u < t, C (f i)) ≤ 1/t+1 := by
    apply short_band (x:=u) h p
    intro i hi
    obtain ⟨hi,lo⟩ := mem_filter.mp hi
    obtain ⟨a,b,_⟩ := cond i hi
    exact ⟨a,b,by linarith⟩
  have high : (∑ i ∈ B with 1-t < step f i-u, C (f i)) ≤ 1/t+1 := by
    apply short_band (x:=u+1-t) h p
    intro i hi
    obtain ⟨hi,hu⟩ := mem_filter.mp hi
    obtain ⟨a,_,b⟩ := cond i (mem_filter.mp hi).1
    exact ⟨a,by linarith,by linarith⟩
  have rest : (∑ i ∈ B with ¬1-t < step f i-u, C (f i)) ≤ 1/t+1 := by
    apply regular_band (u:=u) h p
    intro i
    simp only [B,A,mem_filter,not_lt]
    constructor
    · exact fun ⟨⟨⟨a,_⟩,b⟩,c⟩ => ⟨a,b,c⟩
    · rintro ⟨a,b,c⟩
      exact ⟨⟨⟨a,Int.floor_eq_iff.mpr ⟨by linarith,by linarith⟩⟩,b⟩,c⟩
  have m1 := sum_filter_add_sum_filter_not A (fun i => step f i-u < t) (fun i => C (f i))
  have m2 := sum_filter_add_sum_filter_not B (fun i => 1-t < step f i-u) (fun i => C (f i))
  change (∑ i ∈ A, C (f i)) ≤ _
  rw [← m1,← m2]
  linarith only [low,high,rest]

theorem second_test (h : Curved f m n t) (p : 0 < t) (pt : t ≤ 1/10)
    (mn : m ≤ n) :
    (∑ i ∈ Ico m n, C (f i)) ≤ 7*((n-m:ℕ)*t+1/t) := by
  let A := Icc ⌊step f m⌋ ⌊step f n⌋
  have inside : ∀ i ∈ Ico m n, ⌊step f i⌋ ∈ A := by
    intro i hi
    obtain ⟨l,r⟩ := mem_Ico.mp hi
    exact mem_Icc.mpr ⟨Int.floor_mono (curved_mono h le_rfl l r.le),
      Int.floor_mono (curved_mono h l r.le le_rfl)⟩
  have card : (A.card:ℝ) ≤ 2*(n-m:ℕ)*t^2+2 := by
    have le := Int.floor_mono (curved_mono h le_rfl mn le_rfl)
    rw [show A=Icc ⌊step f m⌋ ⌊step f n⌋ from rfl, Int.card_Icc,
      ← Int.cast_natCast,Int.toNat_of_nonneg (by omega)]
    push_cast
    linarith only [Int.floor_le (step f n), Int.lt_floor_add_one (step f m),
      (curved_bounds h le_rfl mn le_rfl).2]
  rw [← sum_fiberwise_of_maps_to inside (fun i => C (f i))]
  have H := sum_le_card_nsmul A
    (fun u => ∑ i ∈ Ico m n with ⌊step f i⌋=u, C (f i)) (3*(1/t+1))
    (fun u _ => one_floor h p u)
  rw [nsmul_eq_mul] at H
  refine H.trans ((mul_le_mul_of_nonneg_right card (by positivity)).trans ?_)
  have g : 0 < (n-m:ℕ)*t+1/t := by positivity
  calc
    _ = 6*(1+t)*((n-m:ℕ)*t+1/t) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [pt]) g.le

end
end Cubic
