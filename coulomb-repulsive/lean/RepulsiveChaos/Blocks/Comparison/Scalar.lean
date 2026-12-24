module
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.BigOperators.Group.List

@[expose] public section
namespace RepulsiveChaos.BlockTestSplit
open Classical

/-- Algebraic core of LW2-16. The number of steps is charged by H/D and
the sum of their lengths by H; the two contributions are kept separate. -/
theorem lw_sum_scalar (Cs Cfar Csmall Ccross Cg Csize Cstar c₀ c₁ : ℝ)
    (hc : 0 < Cs ∧ 0 < Cfar ∧ 0 < Csmall ∧ 0 < Ccross ∧ 0 < Cg ∧
      0 < Csize ∧ 0 < Cstar ∧ 0 < c₀ ∧ c₀ ≤ 1 ∧ 0 < c₁ ∧ c₁ ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (L D H W s p k Y Ymix : ℝ) (K : ℕ) (ℓs : List ℝ),
      1 ≤ L → 0 < D → D ≤ H → 0 < W → 0 ≤ s → 0 ≤ p →
      Cstar*p ≤ k → 0 ≤ Ymix → Ymix ≤ Y →
      (∀ x ∈ ℓs, 0 ≤ x ∧ x ≤ c₁*c₀*D) → ℓs.sum ≤ H →
      (ℓs.length:ℝ) ≤ ℓs.sum/(c₁*c₀*D) + 1 →
      (ℓs.map (fun ℓ => 2*(Cfar*k^2*D*ℓ) + Csmall*L^3*k*(s^2+s*D) +
        Csize*p*(Ccross*L^K*s^2*(1+ℓ/(L*D))) +
        Cg*L^(K+3)*(Csize*p)*(s^2+s*D+s^3/W))).sum + (Cs+Cg)*Ymix ≤
      C*L^(K+3)*(Y+k^2*D*H+(H/D)*k*(s^2+s*D+s^3/W)) := by
  obtain ⟨hCs,hCf,hCsmall,hCcross,hCg,hCsize,hCstar,hc0,hc0',hc1,hc1'⟩ := hc
  let M := 1/(c₁*c₀)+1
  let E := Csmall+2*Csize*Ccross/Cstar+Cg*Csize/Cstar
  have hM : 0 < M := by dsimp [M]; positivity
  have hE : 0 < E := by dsimp [E]; positivity
  refine ⟨2*Cfar+M*E+Cs+Cg,by positivity,?_⟩
  intro L D H W s p k Y Ymix K ℓs hL hD hDH hW hs hp hpk hYm hYY hstep hsum hlen
  have hL0 : 0 < L := by linarith
  have hH : 0 < H := hD.trans_le hDH
  have hk : 0 ≤ k := (mul_nonneg hCstar.le hp).trans hpk
  have hY : 0 ≤ Y := hYm.trans hYY
  have hp' : p ≤ k/Cstar := by rw [le_div_iff₀ hCstar]; simpa [mul_comm] using hpk
  let U := L^(K+3)
  let X := s^2+s*D+s^3/W
  have hX : 0 ≤ X := by dsimp [X]; positivity
  have hX1 : s^2+s*D ≤ X := by dsimp [X]; exact le_add_of_nonneg_right (by positivity)
  have hX2 : s^2 ≤ X := by dsimp [X]; nlinarith [mul_nonneg hs hD.le,div_nonneg (pow_nonneg hs 3) hW.le]
  have hU : 1 ≤ U := one_le_pow₀ hL
  have hU0 : 0 < U := by linarith
  have hU3 : L^3 ≤ U := pow_le_pow_right₀ hL (by omega)
  have hUK : L^K ≤ U := pow_le_pow_right₀ hL (by omega)
  have hHD : 1 ≤ H/D := by rw [le_div_iff₀ hD,one_mul]; exact hDH
  have hnum : (ℓs.length:ℝ) ≤ M*(H/D) := by
    refine hlen.trans ?_
    calc
      _ ≤ H/(c₁*c₀*D)+1 := add_le_add (div_le_div_of_nonneg_right hsum (by positivity)) le_rfl
      _ = (1/(c₁*c₀))*(H/D)+1 := by field_simp
      _ ≤ (1/(c₁*c₀))*(H/D)+H/D := add_le_add le_rfl hHD
      _ = _ := by dsimp [M]; ring
  have hpoint (x : ℝ) (hx : x ∈ ℓs) : 2*(Cfar*k^2*D*x) + Csmall*L^3*k*(s^2+s*D) +
        Csize*p*(Ccross*L^K*s^2*(1+x/(L*D))) +
        Cg*U*(Csize*p)*X ≤ 2*Cfar*k^2*D*x+E*U*k*X := by
    have hx0 := (hstep x hx).1
    have hxx : x ≤ L*D := by
      calc
        x ≤ c₁*c₀*D := (hstep x hx).2
        _ ≤ 1*1*D := by gcongr
        _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right hL hD.le
    have hdiv : 1+x/(L*D) ≤ 2 := by
      have h' := (div_le_one (by positivity : 0 < L*D)).2 hxx
      linarith
    have hdiv0 : 0 ≤ 1+x/(L*D) := by positivity
    have ha : Csmall*L^3*k*(s^2+s*D) ≤ Csmall*U*k*X := by gcongr
    have hb : Csize*p*(Ccross*L^K*s^2*(1+x/(L*D))) ≤ Csize*(k/Cstar)*(Ccross*U*X*2) := by gcongr
    have hc' : Cg*U*(Csize*p)*X ≤ Cg*U*(Csize*(k/Cstar))*X := by gcongr
    calc
      _ ≤ 2*(Cfar*k^2*D*x)+Csmall*U*k*X+Csize*(k/Cstar)*(Ccross*U*X*2)+Cg*U*(Csize*(k/Cstar))*X := add_le_add (add_le_add (add_le_add le_rfl ha) hb) hc'
      _ = _ := by dsimp [E]; ring
  let F (x : ℝ) := 2*(Cfar*k^2*D*x) + Csmall*L^3*k*(s^2+s*D) +
        Csize*p*(Ccross*L^K*s^2*(1+x/(L*D))) + Cg*U*(Csize*p)*X
  have hlist_aux (xs : List ℝ) (hx : ∀ x ∈ xs, F x ≤ 2*Cfar*k^2*D*x+E*U*k*X) :
      (xs.map F).sum ≤ 2*Cfar*k^2*D*xs.sum+(xs.length:ℝ)*(E*U*k*X) := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      have hh := hx x (by simp)
      have ih' := ih (fun y hy => hx y (by simp [hy]))
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
      linarith
  have hlist := hlist_aux ℓs hpoint
  change (ℓs.map (fun ℓ => 2*(Cfar*k^2*D*ℓ) + Csmall*L^3*k*(s^2+s*D)+
      Csize*p*(Ccross*L^K*s^2*(1+ℓ/(L*D)))+Cg*U*(Csize*p)*X)).sum+(Cs+Cg)*Ymix ≤ _
  calc
    _ ≤ 2*Cfar*k^2*D*ℓs.sum+(ℓs.length:ℝ)*(E*U*k*X)+(Cs+Cg)*Ymix := add_le_add hlist le_rfl
    _ ≤ 2*Cfar*k^2*D*H+(M*(H/D))*(E*U*k*X)+(Cs+Cg)*Y := by gcongr
    _ ≤ 2*Cfar*U*k^2*D*H+(M*(H/D))*(E*U*k*X)+(Cs+Cg)*U*Y := by
      have ha : 2*Cfar*k^2*D*H ≤ 2*Cfar*U*k^2*D*H := by
        calc _ ≤ (2*Cfar*k^2*D*H)*U := le_mul_of_one_le_right (by positivity) hU
             _ = _ := by ring
      have hb : (Cs+Cg)*Y ≤ (Cs+Cg)*U*Y := by
        calc _ ≤ ((Cs+Cg)*Y)*U := le_mul_of_one_le_right (by positivity) hU
             _ = _ := by ring
      exact add_le_add (add_le_add ha le_rfl) hb
    _ = (Cs+Cg)*(U*Y)+(2*Cfar)*(U*k^2*D*H)+(M*E)*(U*(H/D)*k*X) := by ring
    _ ≤ (2*Cfar+M*E+Cs+Cg)*(U*Y)+(2*Cfar+M*E+Cs+Cg)*(U*k^2*D*H)+
        (2*Cfar+M*E+Cs+Cg)*(U*(H/D)*k*X) := by
      have hME : 0 ≤ M*E := mul_nonneg hM.le hE.le
      have h1 : Cs+Cg ≤ 2*Cfar+M*E+Cs+Cg := by linarith
      have h2 : 2*Cfar ≤ 2*Cfar+M*E+Cs+Cg := by linarith
      have h3 : M*E ≤ 2*Cfar+M*E+Cs+Cg := by linarith
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right h1 (by positivity))
        (mul_le_mul_of_nonneg_right h2 (by positivity))) (mul_le_mul_of_nonneg_right h3 (by positivity))
    _ = _ := by ring

end RepulsiveChaos.BlockTestSplit
