module

public import RieszChaos.ProofsB.InfoGram.ScoreTimeContinuityFromBounds
public import RieszChaos.Proofs.PosteriorFisher

/-! # Joint continuity in observation variables at closed-box parameter faces -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set RieszChaos.Proofs

/-- A uniform parameter Hessian bounds genuine one-sided score
difference quotients even at the faces of the posterior cube. -/
theorem infoGram_closed_box_score_continuity {Ω : Type*} [TopologicalSpace Ω]
    {ell : ℕ} {d B : ℝ} (hd : 0 < d) (hB : 0 ≤ B)
    (F : Euc ell→Ω→ℝ)
    (hCont : ∀ x∈cube 0 d,Continuous (F x))
    (hD : ∀ z,ContDiffOn ℝ 3 (fun x=>F x z) (cube 0 d))
    (hH : ∀ z x,x∈cube 0 d→∀ i j,|hessCoord (cube 0 d) (fun y=>F y z) x i j| ≤ B)
    {x : Euc ell} (hx : x∈cube 0 d) (i : Fin ell) :
    Continuous (fun z=>scoreCoord (cube 0 d) (fun y=>F y z) x i) := by
  let t₀ := (x i+d)/(2*d)
  let e := if t₀≤(1:ℝ)/2 then (1:ℝ) else 0
  let clock (s : ℝ) := (1-s)*t₀+s*e
  let P (s : ℝ) := coordLine x d i (clock s)
  let C := 2*d*(e-t₀)
  have h₀ : t₀∈Icc (0:ℝ) 1 := coordLine_t_mem x d hd hx i
  have he : e∈Icc (0:ℝ) 1 := by dsimp [e]; split <;> norm_num
  have hne : C≠0 := by
    have h : e≠t₀ := by dsimp [e]; split <;> linarith
    exact mul_ne_zero (by positivity : (2*d)≠0) (sub_ne_zero.mpr h)
  have hClock (s : ℝ) (hs : s∈Icc (0:ℝ) 1) : clock s∈Icc (0:ℝ) 1 :=
    (convex_Icc (0:ℝ) 1) h₀ he (sub_nonneg.mpr hs.2) hs.1 (by ring)
  have hP (s : ℝ) (hs : s∈Icc (0:ℝ) 1) : P s∈cube 0 d := coordLine_mem x d hd hx i _ (hClock s hs)
  have hp₀ : P 0=x := by simpa [P,clock,t₀] using coordLine_at x d hd i
  have hDiff (s : ℝ) : P s-x=(C*s) • (EuclideanSpace.single i (1:ℝ) : Euc ell) := by
    have ht : -d+2*d*t₀-x i=0 := by dsimp [t₀]; field_simp [hd.ne']; ring
    unfold P coordLine
    rw [add_sub_cancel_left]
    congr 1
    dsimp only [clock,C]
    linarith only [ht]
  let score (s : ℝ) (z : Ω) := scoreCoord (cube 0 d) (fun y=>F y z) (P s) i
  let D₀ (s : ℝ) (z : Ω) := C*score s z
  have hDer (z : Ω) (s : ℝ) (hs : s∈Icc (0:ℝ) 1) :
      HasDerivWithinAt (fun q=>F (P q) z) (D₀ s z) (Icc 0 1) s := by
    have H : HasDerivAt clock (e-t₀) s := by
      have hh := (((hasDerivAt_id s).const_mul (e-t₀)).const_add t₀)
      convert hh using 1
      · funext v
        dsimp [clock]; ring
      · ring
    have H' := (coordLine_score_derivative d hd x hx i (fun y=>F y z) (hD z)
      (clock s) (hClock s hs)).scomp s H.hasDerivWithinAt hClock
    convert H' using 1
    · rfl
    · dsimp [D₀,C,score,P]; ring
  have hLip (z : Ω) (s : ℝ) (hs : s∈Icc (0:ℝ) 1) :
      |D₀ s z-D₀ 0 z| ≤ (|C| *(ell:ℝ)*B*|C|)*s := by
    have H := score_coordinate_lipschitz (cube 0 d) (cube_convex 0 _)
      (cube_uniqueDiff 0 _ hd) (fun y=>F y z) (hD z) B hB (hH z) x (P s) hx (hP s hs) i
    rw [hDiff,norm_smul,PiLp.norm_single,norm_one,mul_one,Real.norm_eq_abs,abs_mul,abs_of_nonneg hs.1] at H
    change |C*score s z-C*score 0 z| ≤ _
    rw [← mul_sub,abs_mul]
    have h := mul_le_mul_of_nonneg_left H (abs_nonneg C)
    unfold score
    rw [hp₀]
    exact h.trans_eq (by ring)
  have H := infoGram_score_time_continuity_from_bounds (show (0:ℝ)<1 by norm_num)
    (by positivity : 0 ≤ |C| *(ell:ℝ)*B*|C|) (fun s z=>F (P s) z) D₀
    (fun s hs=>hCont _ (hP s hs)) hDer hLip
  have H' := H.const_mul (C⁻¹)
  convert H' using 1
  funext z
  dsimp [D₀,score]
  rw [hp₀,←mul_assoc,inv_mul_cancel₀ hne,one_mul]

end RieszChaos.ProofsB
