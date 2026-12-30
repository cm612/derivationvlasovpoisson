module

public import RieszChaos.ProofsB.Cut.AsmPathJet

@[expose] public section
namespace RieszChaos.ProofsB

open Set MeasureTheory
open scoped InnerProductSpace

set_option maxHeartbeats 750000 in
/-- The moving absolute-time derivative of the raw symbol is exactly the
transport quantity measured in the one-row transportation estimate. -/
theorem cut_asm_moving_raw_jet (D : CutTrial) (hf : cut_flow_smooth D)
    (n : ℕ) {N : ℕ} (hN : 1 ≤ N) (ha : cut_moving_symbol D N)
    (s u : ℝ) (hs : s ∈ profileTimeInterval D.T)
    (hsu : s+u ∈ profileTimeInterval D.T) {i j : Fin N} (hij : i ≠ j)
    (Z : Config N) :
    fderiv ℝ (cut_moving_raw D n N i j (s+u)) (s,Z)
      (1,RieszChaos.rieszParticleField D.α Z) =
        cut_LT D.flow (D.a N) D.χ D.row n s i j u Z := by
  let : ContinuousSMul ℝ Pos := inferInstance
  let : ContinuousSMul ℝ Phase := Prod.continuousSMul
  let : ContinuousSMul ℝ (Phase × Phase) := Prod.continuousSMul
  let Y (k : Fin N) := predictedPath D.α D.χ D.row D.flow.Φ n s N i j k u Z
  let V := RieszChaos.rieszParticleField D.α Z
  let T (k : Fin N) := S10Corrected.testedVariationTs D.α D.T D.χ D.row D.flow.Φ n s N i j k n u Z
  let P (x : ℝ × Config N) :=
    (cut_moving_path D n N i j i (s+u) x, cut_moving_path D n N i j j (s+u) x)
  let Q (p : Phase × Phase) := cut_Q D N (s+u) p.1 p.2
  have hP₁ := (cut_moving_path_smooth D hf n hN i j i).diff (s+u) (s,Z)
  have hP₂ := (cut_moving_path_smooth D hf n hN i j j).diff (s+u) (s,Z)
  have hP₀ : P (s,Z) = (Y i,Y j) := by simp [P,Y,cut_moving_path]
  have hsym : Differentiable ℝ (D.a N (s+u)) := by
    simpa only [flowClamp_eq_of_mem hsu] using ha.diff (s+u)
  let K (y : Phase × Phase) : Pos := position y.1-position y.2
  let W (y : Phase × Phase) : Pos := velocity y.1-velocity y.2
  have hK : Differentiable ℝ K := differentiable_fst.fst.sub differentiable_snd.fst
  have hW : Differentiable ℝ W := differentiable_fst.snd.sub differentiable_snd.snd
  have hF : Differentiable ℝ (predictionForce D.α D.χ D.row N) :=
    (cut_moving_kernel D hN).differentiable (by norm_num)
  have hG : Differentiable ℝ (fun v : Pos => 1 - D.χ (‖v‖ / signW D.row N)) :=
    (cut_moving_velocity D hN).differentiable (by norm_num)
  have hQ : Differentiable ℝ Q :=
    (((hsym.comp differentiable_fst).sub (hsym.comp differentiable_snd)).inner ℝ
      (hF.comp hK)).mul (hG.comp hW)
  have hraw : cut_moving_raw D n N i j (s+u) = Q ∘ P := by
    funext x
    unfold cut_moving_raw Q P cut_Q
    rw [flowClamp_eq_of_mem hsu]
    rfl
  have hDer (k : Fin N) (hk : k = i ∨ k = j) :
      fderiv ℝ (cut_moving_path D n N i j k (s+u)) (s,Z) (1,V) = T k := by
    let F (p : ℝ × ℝ × Config N) :=
      predictedPath D.α D.χ D.row D.flow.Φ n p.2.1 N i j k p.1 p.2.2
    have h := cut_asm_path_jet (α := D.α) D.hT hs Z
      ((cut_moving_predicted D hf n hN i j k).differentiable (by norm_num) (u,s,Z))
    change fderiv ℝ (fun x : ℝ × Config N => F (s+u-x.1,x)) (s,Z) (1,V) =
      S10Corrected.mathcalTs D.α D.T N s u Z (fun t v W => F (v,t,W)) at h
    change _ = S10Corrected.mathcalTs D.α D.T N s u Z
      (fun t v W => testedPath D.α D.χ D.row D.flow.Φ n t N i j k n v W)
    have he : (fun t v W => F (v,t,W)) =
        (fun t v W => testedPath D.α D.χ D.row D.flow.Φ n t N i j k n v W) := by
      funext t v W
      rcases hk with rfl | rfl <;> simp [F,predictedPath,hij,hij.symm]
    rw [he] at h
    exact h
  have hPD : HasFDerivAt P
      ((fderiv ℝ (cut_moving_path D n N i j i (s+u)) (s,Z)).prod
        (fderiv ℝ (cut_moving_path D n N i j j (s+u)) (s,Z))) (s,Z) :=
    hP₁.hasFDerivAt.prodMk hP₂.hasFDerivAt
  rw [hraw,(hQ (P (s,Z))).hasFDerivAt.comp (s,Z) hPD |>.fderiv]
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.prod_apply,hP₀]
  rw [hDer i (Or.inl rfl),hDer j (Or.inr rfl)]
  rfl

end RieszChaos.ProofsB
