/-
  Iulian Robert Andrei · Independent researcher, Bucharest, Romania.
  OpenAI Codex assisted as a research, proof and verification tool.
-/
import Cubic.Reciprocal

namespace Cubic
open Finset Window
noncomputable section

open Real

/-- Shared parameters for the large range. -/
structure Scale (X L H : ℝ) : Prop where
  x : 0 < X
  l : 50 ≤ L
  h : 0 < H
  eq : 64*L*H = X
  big : 37500*L^4 ≤ √X

variable {X L H w : ℝ} {a b : ℕ}

namespace Scale

theorem lp (s : Scale X L H) : 0 < L := lt_of_lt_of_le (by norm_num) s.l

theorem l2 (s : Scale X L H) : 2500 ≤ L^2 := by nlinarith [s.l]

theorem xl (s : Scale X L H) : 1406250000*L^8 ≤ X := by
  have g := pow_le_pow_left₀ (by positivity) s.big 2
  rw [sq_sqrt s.x.le] at g
  linarith only [g]

theorem x7 (s : Scale X L H) : 70000000000*L^7 ≤ X := by
  have := s.lp
  linarith only [s.xl,mul_le_mul_of_nonneg_right s.l (show 0 ≤ L^7 by positivity),
    show 0 < L^7 by positivity]

theorem h4 (s : Scale X L H) : 1000000000*L^4 ≤ H := by
  have lp := s.lp
  apply le_of_mul_le_mul_left _ lp
  linarith only [s.x7,s.eq,mul_le_mul_of_nonneg_right s.l2 (show 0 ≤ L^5 by positivity),
    show 0 < L^5 by positivity]

theorem h2 (s : Scale X L H) : 1000000000*L^2 ≤ H := by
  linarith only [s.h4, s.l2, mul_le_mul_of_nonneg_right s.l2 (sq_nonneg L)]

theorem hs (s : Scale X L H) : H*3200 ≤ X := by
  linarith only [s.eq,mul_le_mul_of_nonneg_right s.l s.h.le]

theorem big_sqrt (s : Scale X L H) : √X ≤ 0.00175*H/L^3 := by
  have lp := s.lp
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ lp
  linarith only [mul_le_mul_of_nonneg_right s.big (sqrt_nonneg X),mul_self_sqrt s.x.le,
    s.eq,s.x]

theorem direct_inv (s : Scale X L H) {t : ℝ} (tp : 0 < t)
    (bound : 4 ≤ t^2*X) : 1/t ≤ 0.001*H/L := by
  have lp := s.lp
  have hp := s.h
  have tr : 2 ≤ t*√X := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_sqrt s.x.le]
    norm_num
    exact bound
  calc
    _ ≤ √X/2 := by rw [div_le_div_iff₀ tp (by norm_num)]; linarith only [tr]
    _ ≤ 0.001*H/L := by
      have g := (le_div_iff₀ (by positivity : 0 < L^3)).mp s.big_sqrt
      rw [le_div_iff₀ lp]
      linarith only [g,hp,mul_le_mul_of_nonneg_right s.l2 (show 0 ≤ √X*L by positivity),
        show 0 ≤ √X*L by positivity]

theorem shifted_inv (s : Scale X L H) {t : ℝ} (tp : 0 < t)
    (bound : 1/4 ≤ t^2*L^2*X) : 1/t ≤ 0.0035*H/L^2 := by
  have lp := s.lp
  have tr : 1/2 ≤ t*L*√X := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,sq_sqrt s.x.le]
    linarith only [bound]
  calc
    _ ≤ 2*L*√X := by rw [div_le_iff₀ tp]; linarith only [tr]
    _ ≤ _ := by
      rw [le_div_iff₀ (by positivity)]
      linarith only [(le_div_iff₀ (by positivity : 0 < L^3)).mp s.big_sqrt]

end Scale

theorem direct_cos (s : Scale X L H) (mn : a ≤ b) (lo : X ≤ a)
    (hi : (b:ℝ)+2 ≤ 1.01*X) (size : ((b-a:ℕ):ℝ) ≤ 1.001*H)
    (wl : 4*X^2 ≤ w) (wu : w*625*L^2 ≤ X^3) :
    (∑ i ∈ Ico a b, C (fracPhase w i)) ≤ 0.3*H/L := by
  have xp := s.x
  have wp : 0 < w := lt_of_lt_of_le (by positivity) wl
  have lp := s.lp
  have hp := s.h
  let t := √(w/X^3)
  have tp : 0 < t := by unfold t; positivity
  have eq : t^2*X^3=w := by unfold t; rw [sq_sqrt (by positivity),div_mul_cancel₀ _ (by positivity)]
  have up : t*L ≤ 0.04 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [mul_pow]
    apply le_of_mul_le_mul_right _ (show 0 < X^3 by positivity)
    rw [← eq] at wu
    linarith only [wu]
  have low : 4 ≤ t^2*X := by
    apply le_of_mul_le_mul_right _ (show 0 < X^2 by positivity)
    linarith only [wl,eq]
  have pt : t ≤ 1/10 := by nlinarith [s.l]
  have test := second_test (direct_curved xp wp lo hi) tp pt mn
  refine test.trans ?_
  rw [le_div_iff₀ lp]
  have ip := (le_div_iff₀ lp).mp (s.direct_inv tp low)
  linarith only [ip,mul_le_mul size up (show 0 ≤ t*L by positivity) (by positivity),hp]

end
end Cubic
