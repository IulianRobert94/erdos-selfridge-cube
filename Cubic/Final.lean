/-
  Iulian Robert Andrei · Independent researcher, Bucharest, Romania.
  OpenAI Codex assisted as a research, proof and verification tool.
-/
import Cubic.Endpoints
import Cubic.Rows
import Cubic.Large

namespace Cubic
open Finset Window
noncomputable section

/-- Exactly the middle-range input checked by the integer certificates. -/
def Quadruples : Prop :=
  ∀ k n : ℕ, 20000 ≤ k → k < 2*10^23 → k^2 < n → n ≤ k^3 →
    ∃ u p q r s a b c d f j : ℕ, Row k n u p q r s a b c d f j

def InitialDigits : Prop :=
  ∀ k n : ℕ, 287 ≤ k → k < 20000 → k^2 < n → n ≤ k^3 → Hit k n

def InitialAll : Prop :=
  ∀ k n : ℕ, 36 ≤ k → k < 20000 → k^2 < n → n ≤ k^3 → ¬Good k n

theorem beyond_square (th : ThetaBound) (mid : Quadruples)
    {k n : ℕ} (hk : 20000 ≤ k) (hn : k^2 < n) (hu : n ≤ k^3) :
    Hit k n := by
  rcases lt_or_ge k (2*10^23) with h|h
  · obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hr⟩ := mid k n hk h hn hu
    exact hit_of_row hr
  · exact cube_large th h hn.le hu

theorem units_carry (th : ThetaBound) (mid : Quadruples) (init : InitialDigits)
    (pairs : Blocks) (first : Initial)
    (k n : ℕ) (hk : 287 ≤ k) (hn : 2*k ≤ n) (hu : n ≤ k^3) :
    ∃ p : ℕ, Nat.Prime p ∧ k < 2*p ∧ p ≤ k ∧ p ∣ n.choose k ∧ n % p < k % p := by
  rcases le_or_gt n (k^2) with h|h
  · exact upper_half th pairs first k n (by omega) hn h
  rcases lt_or_ge k 20000 with b|b
  · exact init k n hk b h hu
  · exact beyond_square th mid b h hu

def Cutoff (z : ℕ) : Prop :=
  ∀ k n : ℕ, z ≤ k → 2*k ≤ n → n ≤ k^3 →
    ∃ p : ℕ, Nat.Prime p ∧ k < 2*p ∧ p ≤ k ∧ p ∣ n.choose k

theorem sharp_upper_half (th : ThetaBound) (mid : Quadruples) (init : InitialDigits)
    (pairs : Blocks) (first : Initial) : IsLeast {z : ℕ | Cutoff z} 287 := by
  constructor
  · intro k n hk hn hu
    obtain ⟨p,hp,l,u,d,_⟩ := units_carry th mid init pairs first k n hk hn hu
    exact ⟨p,hp,l,u,d⟩
  · intro z hz
    by_contra! h
    exact fails_at_286 (hz 286 15018454 (by omega) (by decide) (by decide))

theorem cubic_conjecture (th : ThetaBound) (mid : Quadruples) (init : InitialAll)
    (pairs : Blocks) (first : Initial) (small : Small) (low : Low)
    (k n : ℕ) (hk : 35 < k) (hn : k+2 ≤ n) (hu : n ≤ k^3) :
    ∃ p : ℕ, Nat.Prime p ∧ p ≤ k ∧ p ∣ n.choose k := by
  by_contra! no
  have good : Good k n := no
  rcases le_or_gt n (k^2) with h|h
  · have := (square_conjecture th pairs first small low k n (by omega) hn h).mp good
    omega
  rcases lt_or_ge k 20000 with b|b
  · exact init k n hk b h hu good
  · obtain ⟨p,hp,_,le,d,_⟩ := beyond_square th mid b h hu
    exact good p hp le d

def AllCutoff (z : ℕ) : Prop :=
  ∀ k n : ℕ, z ≤ k → k+2 ≤ n → n ≤ k^3 →
    ∃ p : ℕ, Nat.Prime p ∧ p ≤ k ∧ p ∣ n.choose k

theorem sharp_cubic (th : ThetaBound) (mid : Quadruples) (init : InitialAll)
    (pairs : Blocks) (first : Initial) (small : Small) (low : Low) :
    IsLeast {z : ℕ | AllCutoff z} 36 := by
  constructor
  · intro k n hk hn hu
    exact cubic_conjecture th mid init pairs first small low k n hk hn hu
  · intro z hz
    by_contra! h
    obtain ⟨p,hp,u,d⟩ := hz 35 37619 (by omega) (by decide) (by decide)
    exact fails_at_35 p hp u d

end
end Cubic
