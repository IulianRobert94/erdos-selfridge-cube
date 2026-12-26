/-
  Iulian Robert Andrei · Independent researcher, Bucharest, Romania.
  OpenAI Codex assisted as a research, proof and verification tool.
-/
import Cubic.Sums
import Cubic.Width

namespace Cubic
open Finset Window
noncomputable section

open Real

variable {X L H : ℝ} {a b k n p R : ℕ}

theorem single_strip {n k p : ℕ} (ht : Top k p) (nd : k % p ≤ n % p) :
    0 < (Q n p : ℝ) - (n:ℝ)/p ∧
    (Q n p : ℝ) - (n:ℝ)/p ≤ (2*(p:ℝ) - k)/p := by
  obtain ⟨hp,hp2,hpk⟩ := ht
  have hkp : k % p = k - p := by
    rw [Nat.mod_eq_sub_mod hpk, Nat.mod_eq_of_lt (by omega)]
  have he : (n:ℝ) = (p:ℝ)*↑(n / p : ℕ) + ↑(n % p) := by
    exact_mod_cast (Nat.div_add_mod n p).symm
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have hn : (↑(n%p):ℝ) < p := by exact_mod_cast Nat.mod_lt n hp.pos
  have hn' : (k:ℝ) ≤ p + (↑(n%p):ℝ) := by
    exact_mod_cast (show k ≤ p + n%p by omega)
  rw [sub_pos, div_lt_iff₀ hp0, sub_le_iff_le_add, ← add_div, le_div_iff₀ hp0]
  unfold Q
  rw [Int.cast_add,Int.cast_one,Int.cast_natCast]
  constructor <;> nlinarith only [he, hn, hn']

theorem single_error {n k p : ℕ} {x h a : ℝ} (hx : (k:ℝ) = 2*x)
    (hx0 : 0 < x) (hh : 0 ≤ h) (ha : 0 ≤ a)
    (top : Top k p) (miss : k % p ≤ n % p)
    (pl : x ≤ p) (pu : (p:ℝ) ≤ x + a*(h*x)) :
    0 < (Q n p : ℝ) - (n:ℝ)/p ∧ (Q n p : ℝ) - (n:ℝ)/p ≤ 2*a*h := by
  obtain ⟨lo,hi⟩ := single_strip top miss
  refine ⟨lo,hi.trans ((div_le_iff₀ (hx0.trans_le pl)).mpr ?_)⟩
  linarith only [hx,pu,mul_le_mul_of_nonneg_left pl (show 0 ≤ 2*a*h by positivity)]

def wave (n p i : ℕ) : ℝ := i * ((n:ℝ)/p)

theorem close_cos {x : ℝ} {m : ℤ} (e : |x-m| ≤ 0.070) : 0.90 ≤ C x := by
  let y := π*(x-(m:ℝ))
  have small : |y| ≤ 0.221 := by
    unfold y
    rw [abs_mul,abs_of_pos pi_pos]
    have := mul_le_mul pi_lt_d2.le e (abs_nonneg _) (by norm_num)
    linarith
  have sq : sin y ^ 2 ≤ 0.221 ^ 2 := sq_le_sq.mpr
    ((abs_sin_le_abs.trans small).trans (le_abs_self _))
  have id : 2*π*x=2*y+(m:ℝ)*(2*π) := by unfold y; ring
  rw [C,id,cos_add_int_mul_two_pi,cos_two_mul]
  linarith only [sq,sin_sq_add_cos_sq y]

theorem near_integer (s : Scale X L H) (hx : (k:ℝ)=2*X) (miss : k % p ≤ n % p)
    (pr : p ∈ primes X (X+H)) (rr : (R:ℝ) ≤ 2.22*L) {i j : ℕ}
    (hi : i ∈ range R) (hj : j ∈ range R) :
    0.90 ≤ C (wave n p i - wave n p j) := by
  have xp := s.x
  have hp := s.h
  obtain ⟨prime,l,u⟩ := mem_interval (by positivity) pr
  have top : Top k p := ⟨prime,by exact_mod_cast (show (k:ℝ)<2*p by linarith only [hx,l]),
    by exact_mod_cast (show (p:ℝ) ≤ k by linarith only [s.hs,u,xp,hx])⟩
  have hi' : (i:ℝ) < R := by exact_mod_cast mem_range.mp hi
  have hj' : (j:ℝ) < R := by exact_mod_cast mem_range.mp hj
  have ab : |(j:ℝ)-i| ≤ 2.22*L := by
    rw [abs_le]
    constructor <;> linarith only [hi',hj',rr,Nat.cast_nonneg (α:=ℝ) i,Nat.cast_nonneg (α:=ℝ) j]
  have u' : (p:ℝ) ≤ X+1*(H/X*X) := by rw [div_mul_cancel₀ _ xp.ne', one_mul]; exact u
  obtain ⟨dl,du⟩ := single_error hx xp (by positivity : 0 ≤ H/X)
    zero_le_one top miss l.le u'
  apply close_cos (m:=((i:ℤ)-(j:ℤ))*Q n p)
  unfold wave
  push_cast
  rw [show (i:ℝ)*(n/p:ℝ)-j*(n/p:ℝ)-(i-j)*(Q n p:ℝ) =
    (j-i:ℝ)*((Q n p:ℝ)-n/p) by ring,abs_mul,abs_of_pos dl]
  refine (mul_le_mul ab du dl.le (by have := s.lp; positivity)).trans ?_
  have eq : 2.22*L*(2*1*(H/X))=4.44*L*H/X := by ring
  rw [eq,div_le_iff₀ xp]
  linarith only [s.eq,xp]

theorem kernel_lower (s : Scale X L H) (hx : (k:ℝ)=2*X) (miss : k % p ≤ n % p)
    (pr : p ∈ primes X (X+H)) (rr : (R:ℝ) ≤ 2.22*L) :
    0.90*R^2 ≤ kernel R (wave n p) := by
  have g : (∑ _i ∈ range R, ∑ _j ∈ range R, (0.90:ℝ)) ≤ kernel R (wave n p) :=
    sum_le_sum (fun _ hi => sum_le_sum (fun _ hj => near_integer s hx miss pr rr hi hj))
  simpa only [sum_const,card_range,nsmul_eq_mul] using
    le_trans (show 0.90*(R:ℝ)^2 ≤ _ from by
      simp only [sum_const,card_range,nsmul_eq_mul]; exact le_of_eq (by ring)) g

theorem kernel_upper (s : Scale X L H) (mn : a ≤ b) (lo : X ≤ a)
    (hi : (b:ℝ) ≤ X+H+1) (size : ((b-a:ℕ):ℝ) ≤ 1.001*H)
    (nl : 4*X^2 ≤ n) (nu : (n:ℝ)*4000000000*L^7 ≤ X^4)
    (rr : (R:ℝ) ≤ 2.22*L) :
    (∑ m ∈ Ico a b, kernel R (wave n m)) ≤ R*((b-a:ℕ)+R*(0.3*H/L)) := by
  have lp := s.lp
  have hp := s.h
  rw [← Nat.card_Ico]
  apply kernel_total (by positivity)
  intro i j ij jd
  have j' : (j:ℝ)<R := by exact_mod_cast jd
  have i' : (i:ℝ)+1 ≤ j := by exact_mod_cast ij
  let w := ((j:ℝ)-i)*n
  have wl : 4*X^2 ≤ w := by
    unfold w
    linarith only [nl,mul_le_mul_of_nonneg_right i' (Nat.cast_nonneg (α:=ℝ) n)]
  have wu : w*1800000000*L^6 ≤ X^4 := by
    unfold w
    have d : (j:ℝ)-i ≤ 2.22*L := by linarith only [rr,j',Nat.cast_nonneg (α:=ℝ) i]
    linarith only [nu,mul_le_mul_of_nonneg_right d (show 0 ≤ (n:ℝ)*L^6 by positivity),
      show 0 ≤ (n:ℝ)*L^7 by positivity]
  refine le_trans (le_of_eq ?_) (reciprocal_cos s mn lo hi size wl wu)
  refine sum_congr rfl fun m _ => ?_
  unfold wave fracPhase w C
  rw [← neg_sub, mul_neg, cos_neg]
  congr 2
  ring

end
end Cubic
