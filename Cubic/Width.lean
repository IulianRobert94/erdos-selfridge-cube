/-
  Iulian Robert Andrei · Independent researcher, Bucharest, Romania.
  OpenAI Codex assisted as a research, proof and verification tool.
-/
import Cubic.Scale

namespace Cubic
open Finset Window
noncomputable section

open Real

variable {X L H : ℝ}

theorem log_lower (big : 10^23 ≤ X) : 50 ≤ log X := by
  have xp : 0 < X := lt_of_lt_of_le (by norm_num) big
  rw [le_log_iff_exp_le xp]
  have h := pow_le_pow_left₀ (exp_pos 1).le exp_one_lt_d9.le 50
  rw [← exp_nat_mul] at h
  norm_num at h
  linarith only [h,big]

theorem make_scale (big : 10^23 ≤ X) : Scale X (log X) (X/(64*log X)) := by
  have xp : 0 < X := lt_of_lt_of_le (by norm_num) big
  have ll := log_lower big
  have lp : 0 < log X := by linarith
  refine ⟨xp,ll,by positivity,mul_div_cancel₀ _ (by positivity),?_⟩
  apply le_of_sq_le_sq _ (sqrt_nonneg _)
  rw [sq_sqrt xp.le]
  rcases le_total (log X) 53 with low|high
  · have g := pow_le_pow_left₀ lp.le low 8
    linarith only [g,big]
  have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.7182818283) exp_one_gt_d9.le 53
  rw [← exp_nat_mul] at h
  norm_num at h
  have e : (10:ℝ)^23 ≤ exp 53 := by linarith only [h]
  have ratio : log X ≤ 53*exp ((log X-53)/8) := by
    linarith only [high,add_one_le_exp ((log X-53)/8)]
  have g := pow_le_pow_left₀ lp.le ratio 8
  rw [mul_pow,← exp_nat_mul,show ↑(8:ℕ)*((log X-53)/8)=log X-53 by push_cast; ring] at g
  have h1 := mul_le_mul_of_nonneg_right e (exp_pos (log X-53)).le
  rw [← exp_add,add_sub_cancel,exp_log xp] at h1
  linarith only [g,h1,exp_pos (log X-53)]

namespace Scale

theorem err (s : Scale X (log X) H) (th : ThetaBound)
    {Y : ℝ} (l : X ≤ Y) (u : Y ≤ X+H) : |Chebyshev.theta Y - Y| ≤ 0.001*H := by
  have xp := s.x
  have lp := s.lp
  have yp := xp.trans_le l
  have e : exp 30 ≤ X := (le_log_iff_exp_le xp).mp (by linarith only [s.l])
  refine (th Y (e.trans l)).trans ?_
  have hi := div_le_div_of_nonneg_left (show 0 ≤ 0.0244*Y by positivity)
    (show 0 < (log X)^3 by positivity) (pow_le_pow_left₀ lp.le (log_le_log xp l) 3)
  refine hi.trans ((div_le_iff₀ (by positivity)).mpr ?_)
  linarith only [mul_le_mul_of_nonneg_right s.l2 (show 0 ≤ H*log X from mul_nonneg s.h.le lp.le),
    s.eq,s.hs,u,xp]

theorem supply (s : Scale X (log X) H) (th : ThetaBound) :
    0.99*H ≤ log X * (primes X (X+H)).card := by
  have xp := s.x
  have hp := s.h
  have xv := le_add_of_nonneg_right hp.le (a:=X)
  have low : 0.998*H ≤ Chebyshev.theta (X+H) - Chebyshev.theta X := by
    linarith only [(abs_le.mp (s.err th le_rfl xv)).2,(abs_le.mp (s.err th xv le_rfl)).1]
  have high : Chebyshev.theta (X+H) - Chebyshev.theta X ≤
      (primes X (X+H)).card*(1.001*log X) := by
    rw [theta_sub xv]
    have hi : ∀ p ∈ primes X (X+H), log p ≤ 1.001*log X := by
      intro p h
      obtain ⟨_,l,u⟩ := mem_interval (by positivity) h
      have a := log_le_log (xp.trans l)
        (show (p:ℝ) ≤ 1.001*X by linarith only [s.hs,u,xp])
      rw [log_mul (by norm_num) xp.ne'] at a
      linarith only [a,s.l,log_le_sub_one_of_pos (by norm_num : 0 < (1.001:ℝ))]
    simpa using sum_le_card_nsmul _ _ _ hi
  linarith only [low,high,hp]

end Scale

end
end Cubic
