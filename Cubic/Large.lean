/-
  Iulian Robert Andrei · Independent researcher, Bucharest, Romania.
  OpenAI Codex assisted as a research, proof and verification tool.
-/
import Cubic.Waves

namespace Cubic
open Finset Window
noncomputable section

open Real

variable {X L H : ℝ} {a b k n p R : ℕ}

theorem obstruction (Hpos : 0 < H) (Lpos : 0 < L)
    {A R N : ℝ} (rl : 2.2*L ≤ R) (rr : R ≤ 2.22*L)
    (supply : 0.85*H ≤ L*A) (size : N ≤ 1.001*H)
    (low : A*(0.90*R^2) ≤ R*(N+R*(0.3*H/L))) : False := by
  have rp : 0 < R := lt_of_lt_of_le (by positivity) rl
  have ap : 0 < A := pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) supply) Lpos.le
  have g : A*(0.90*R) ≤ N+R*(0.3*H/L) := by
    apply le_of_mul_le_mul_left _ rp
    linarith only [low]
  have upper : R*(0.3*H/L) ≤ 0.666*H := by
    rw [← mul_div_assoc,div_le_iff₀ Lpos]
    linarith only [mul_le_mul_of_nonneg_right rr Hpos.le]
  linarith only [supply,size,g,upper,mul_le_mul_of_nonneg_left rl ap.le,Hpos]

/-- A units carry up to a fourth power divided by seven logarithms.
The only external input is the published estimate for theta. -/
theorem many_carries (th : ThetaBound) (big : 10^23 ≤ X) (hx : (k:ℝ)=2*X)
    (nl : 4*X^2 ≤ n) (nu : (n:ℝ)*4000000000*(log X)^7 ≤ X^4) :
    0.14*(X/(64*log X)) < log X * ((primes X (X+X/(64*log X))).filter
      (fun p => n % p < k % p)).card := by
  let L := log X
  let H := X/(64*L)
  let a := ⌊X⌋₊+1
  let b := ⌊X+H⌋₊+1
  let R := ⌈2.2*L⌉₊
  have s : Scale X L H := make_scale big
  have xp := s.x
  have lp := s.lp
  have hp := s.h
  have mn : a ≤ b := Nat.add_le_add_right (Nat.floor_mono (by linarith only [hp] : X ≤ X+H)) _
  have lo : X ≤ a := by
    unfold a
    push_cast
    exact (Nat.lt_floor_add_one _).le
  have hi : (b:ℝ) ≤ X+H+1 := by
    unfold b
    push_cast
    exact add_le_add_left (Nat.floor_le (by positivity)) _
  have size : ((b-a:ℕ):ℝ) ≤ 1.001*H := by
    rw [Nat.cast_sub mn]
    linarith only [lo,hi,s.l2,s.h2]
  have rl : 2.2*L ≤ (R:ℝ) := Nat.le_ceil _
  have rr : (R:ℝ) ≤ 2.22*L := by
    have r : (R:ℝ) < 2.2*L+1 := Nat.ceil_lt_add_one (by positivity)
    linarith only [r,s.l]
  have sub : primes X (X+H) ⊆ Ico a b := by
    intro p h
    obtain ⟨_,l,u⟩ := mem_interval (by positivity) h
    exact mem_Ico.mpr ⟨Nat.succ_le_of_lt (Nat.floor_lt xp.le |>.mpr l),
      Nat.lt_succ_of_le (Nat.le_floor u)⟩
  let good := fun p : ℕ => n%p < k%p
  let P := primes X (X+H)
  let A := P.filter (fun p => ¬good p)
  by_contra! h
  have supply : 0.85*H ≤ L*A.card := by
    have card : ((P.filter good).card:ℝ)+A.card=P.card := by
      exact_mod_cast card_filter_add_card_filter_not good (s:=P)
    change L*((P.filter good).card:ℝ) ≤ 0.14*H at h
    have u : 0.99*H ≤ L*P.card := s.supply th
    linarith only [h, u, congrArg (fun z : ℝ => L*z) card]
  apply obstruction hp lp rl rr supply size
  have low := sum_le_sum (s:=A) (fun p h =>
    kernel_lower s hx (le_of_not_gt (mem_filter.mp h).2) (mem_filter.mp h).1 rr)
  rw [sum_const,nsmul_eq_mul] at low
  have subA : A ⊆ Ico a b := (filter_subset _ P).trans sub
  refine low.trans ((sum_le_sum_of_subset_of_nonneg subA
    (fun p _ _ => kernel_nonneg R (wave n p))).trans ?_)
  exact kernel_upper s mn lo hi size nl nu rr

theorem wide_range (th : ThetaBound) (big : 10^23 ≤ X) (hx : (k:ℝ)=2*X)
    (nl : 4*X^2 ≤ n) (nu : (n:ℝ)*4000000000*(log X)^7 ≤ X^4) :
    Hit k n := by
  let H := X/(64*log X)
  let G := (primes X (X+H)).filter (fun p => n%p < k%p)
  have s : Scale X (log X) H := make_scale big
  have hp := s.h
  have xp := s.x
  have pos : 0 < (G.card:ℝ) :=
    pos_of_mul_pos_right ((show 0 < 0.14*H by positivity).trans
      (many_carries th big hx nl nu)) s.lp.le
  obtain ⟨p,hp'⟩ := card_pos.mp (by exact_mod_cast pos : 0 < G.card)
  obtain ⟨he,hd⟩ := mem_filter.mp hp'
  obtain ⟨pr,l,u⟩ := mem_interval (by positivity) he
  have : Fact p.Prime := ⟨pr⟩
  have hc := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n:=n) (k:=k) (p:=p)
  rw [Nat.choose_eq_zero_of_lt hd, zero_mul] at hc
  refine ⟨p,pr,?_,?_,Nat.modEq_zero_iff_dvd.mp hc,hd⟩
  · exact_mod_cast (show (k:ℝ)<2*p by linarith only [hx,l])
  · exact_mod_cast (show (p:ℝ) ≤ k by linarith only [s.hs,u,xp,hx])

theorem cube_large (th : ThetaBound) (big : 2*10^23 ≤ k)
    (nl : k^2 ≤ n) (nu : n ≤ k^3) : Hit k n := by
  let X := (k:ℝ)/2
  have hx : (k:ℝ) = 2*X := by unfold X; ring
  have lx : 10^23 ≤ X := by
    linarith only [hx,show (2:ℝ)*10^23 ≤ k by exact_mod_cast big]
  have s := make_scale lx
  have xp := s.x
  have lp := s.lp
  apply wide_range th lx hx
  · have l : (k:ℝ)^2 ≤ n := by exact_mod_cast nl
    rw [hx] at l
    linarith only [l]
  · have h : (n:ℝ) ≤ (k:ℝ)^3 := by exact_mod_cast nu
    rw [hx] at h
    linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ (log X)^7 by positivity),
      mul_le_mul_of_nonneg_right s.x7 (show 0 ≤ X^3 by positivity),
      show 0 < X^4 by positivity]

end
end Cubic
