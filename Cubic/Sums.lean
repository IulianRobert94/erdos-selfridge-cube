/-
  Iulian Robert Andrei · Independent researcher, Bucharest, Romania.
  OpenAI Codex assisted as a research, proof and verification tool.
-/
import Cubic.Scale
import Cubic.Kernel

namespace Cubic
open Finset Window
noncomputable section

open Real

variable {X L H w : ℝ} {a b D : ℕ}

theorem shift_cos (s : Scale X L H) (mn : a ≤ b) (lo : X ≤ a)
    (hi : (b:ℝ)+32*D+3 ≤ 1.01*X) (size : ((b-a:ℕ):ℝ) ≤ 1.001*H)
    (wl : X^3 ≤ w*625*L^2) (wu : w*1800000000*L^6 ≤ X^4)
    (du : (D:ℝ) ≤ 65*L^2) {i j : ℕ} (hj : i < j) (jd : j < D) :
    (∑ m ∈ Ico a b, C (fracPhase w (m+32*i) - fracPhase w (m+32*j))) ≤ 0.044*H/L^2 := by
  have xp := s.x
  have lp := s.lp
  have hp := s.h
  have wp : 0 < w := by
    by_contra! h
    linarith only [wl,show 0 < X^3 by positivity,
      mul_nonpos_of_nonpos_of_nonneg h (show 0 ≤ 625*L^2 by positivity)]
  let d : ℝ := ↑(32*j-32*i:ℕ)
  have dlo : 32 ≤ d := by unfold d; exact_mod_cast (show 32 ≤ 32*j-32*i by omega)
  have dup : d ≤ 2080*L^2 := by
    have d1 : d ≤ 32*D := by unfold d; exact_mod_cast (show 32*j-32*i ≤ 32*D by omega)
    linarith only [du,d1]
  have dp : 0 < d := by linarith
  let t := √(5*d*w/X^4)
  have tp : 0 < t := by unfold t; positivity
  have eq : t^2*X^4=5*d*w := by
    unfold t
    rw [sq_sqrt (by positivity),div_mul_cancel₀ _ (by positivity)]
  have up : t*L^2 ≤ 0.0025 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [mul_pow]
    apply le_of_mul_le_mul_right _ (show 0 < X^4 by positivity)
    have g := mul_le_mul_of_nonneg_right dup (show 0 ≤ w*L^4 by positivity)
    linarith only [wu,g,congrArg (fun z : ℝ => z*L^4) eq,show 0 < X^4 by positivity]
  have low : 1/4 ≤ t^2*L^2*X := by
    apply le_of_mul_le_mul_right _ (show 0 < X^3 by positivity)
    have g := mul_le_mul_of_nonneg_right dlo (show 0 ≤ w*L^2 by positivity)
    linarith only [wl,g,congrArg (fun z : ℝ => z*L^2) eq,show 0 < X^3 by positivity]
  have pt : t ≤ 1/10 := by linarith only [tp,up,mul_le_mul_of_nonneg_left s.l2 tp.le]
  have hj' : 32*i < 32*j := by omega
  have hi' : (b:ℝ)+↑(32*j:ℕ)+3 ≤ 1.01*X := by
    push_cast
    linarith only [hi,show (j:ℝ) < D by exact_mod_cast jd]
  have test := second_test (shifted_curved xp wp lo hi' hj') tp pt mn
  refine test.trans ?_
  rw [le_div_iff₀ (by positivity)]
  have ip := (le_div_iff₀ (by positivity : 0 < L^2)).mp (s.shifted_inv tp low)
  linarith only [ip,mul_le_mul size up (show 0 ≤ t*L^2 by positivity) (by positivity),hp]

theorem length_cut (s : Scale X L H) {N : ℝ} (np : 0 ≤ N)
    (size : N ≤ 1.001*H) (dl : 64*L^2 ≤ (D:ℝ)) :
    N*(N+D*(0.044*H/L^2)) ≤ D*(0.25*H/L)^2 := by
  have lp := s.lp
  have hp := s.h
  apply le_of_mul_le_mul_right _ (show 0 < L^2 by positivity)
  have eq : N*(N+D*(0.044*H/L^2))*L^2=N^2*L^2+N*D*(0.044*H) := by
    field_simp
  have eq' : (D:ℝ)*(0.25*H/L)^2*L^2=D*(0.25*H)^2 := by field_simp
  rw [eq,eq']
  linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ np size 2) (sq_nonneg L),
    mul_le_mul_of_nonneg_right size (show 0 ≤ D*H by positivity),
    mul_le_mul_of_nonneg_right dl (sq_nonneg H),show 0 ≤ (D:ℝ)*H^2 by positivity]

theorem reciprocal_cos (s : Scale X L H) (mn : a ≤ b) (lo : X ≤ a)
    (hi : (b:ℝ) ≤ X+H+1) (size : ((b-a:ℕ):ℝ) ≤ 1.001*H)
    (wl : 4*X^2 ≤ w) (wu : w*1800000000*L^6 ≤ X^4) :
    (∑ m ∈ Ico a b, C (fracPhase w m)) ≤ 0.3*H/L := by
  let D := ⌈64*L^2⌉₊
  have lp := s.lp
  have hp := s.h
  have dl : 64*L^2 ≤ (D:ℝ) := Nat.le_ceil _
  have du : (D:ℝ) ≤ 65*L^2 := by
    have t : (D:ℝ) < 64*L^2+1 := Nat.ceil_lt_add_one (by positivity)
    linarith only [s.l2,t]
  have dp : 0 < D := Nat.ceil_pos.mpr (by positivity)
  have hi' : (b:ℝ)+32*D+3 ≤ 1.01*X := by
    linarith only [hi,du,s.h2,s.hs,s.l2]
  rcases le_total (w*625*L^2) (X^3) with h|h
  · exact direct_cos s mn lo (by linarith only [hi',Nat.cast_nonneg (α:=ℝ) D]) size wl h
  have cut := length_cut s (by positivity) size dl
  refine (shift_test (fracPhase w) mn (by positivity) dp (by positivity) cut
    (fun _ _ lt jd => shift_cos s mn lo hi' size h wu du lt jd)).trans ?_
  rw [le_div_iff₀ lp,add_mul,div_mul_cancel₀ _ lp.ne']
  have l3 : L^3 ≤ L^4 := by
    linarith only [mul_le_mul_of_nonneg_right s.l (show 0 ≤ L^3 by positivity),
      show 0 < L^3 by positivity]
  linarith only [mul_le_mul_of_nonneg_right du lp.le,l3,s.h4,hp]

end
end Cubic
