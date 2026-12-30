module
public import ChaosF.Gen.DensBasicE
public import ChaosF.Section7.Proofs.MatrixTreeMean
public import ChaosF.Section7.Proofs.MatrixNearMean
public import ChaosF.Section7.Proofs.MatrixStepKernel

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory S6 S7 Classical
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

/-- Speed restriction and the three auxiliary kernels, isolated
from the reference-flow implementation. -/
noncomputable def matrixFiveWeight (U : ℝ) (B C D : Phase→Phase→ℝ) (third : Bool)
    (w : Fin 5→Phase) : ℝ :=
  if ‖(w 0).2‖≤U ∧ ‖(w 1).2‖≤U then
    B (w 0) (w 2)*C (w (if third then 2 else 0)) (w 3)*D (w 3) (w 4) else 0

theorem matrix_five_weight_facts (U : ℝ) (B C D : Phase→Phase→ℝ) (third : Bool)
    (hBm : Measurable (Function.uncurry B)) (hCm : Measurable (Function.uncurry C))
    (hDm : Measurable (Function.uncurry D)) (hB₀ : ∀ z w,0≤B z w)
    (hC₀ : ∀ z w,0≤C z w) (hD₀ : ∀ z w,0≤D z w) :
    Measurable (matrixFiveWeight U B C D third) ∧
    (∀ w,0≤matrixFiveWeight U B C D third w) ∧
    ∀ w (x : Pos),matrixFiveWeight U B C D third (Function.update w 1 (x,(w 1).2))=
      matrixFiveWeight U B C D third w := by
  have hp (i j : Fin 5) : Measurable (fun w : Fin 5→Phase=>(w i,w j)) :=
    (measurable_pi_apply i).prodMk (measurable_pi_apply j)
  have hBm' : Measurable (fun w : Fin 5→Phase=>B (w 0) (w 2)) := hBm.comp (hp 0 2)
  have hCm' : Measurable (fun w : Fin 5→Phase=>C (w (if third then 2 else 0)) (w 3)) :=
    hCm.comp (hp (if third then 2 else 0) 3)
  have hDm' : Measurable (fun w : Fin 5→Phase=>D (w 3) (w 4)) := hDm.comp (hp 3 4)
  refine ⟨?_,?_,?_⟩
  · unfold matrixFiveWeight
    exact Measurable.ite ((measurableSet_le (measurable_pi_apply (0:Fin 5)).snd.norm measurable_const).inter
      (measurableSet_le (measurable_pi_apply (1:Fin 5)).snd.norm measurable_const))
      ((hBm'.mul hCm').mul hDm') measurable_const
  · intro w
    unfold matrixFiveWeight
    split_ifs <;> first | exact mul_nonneg (mul_nonneg (hB₀ _ _) (hC₀ _ _)) (hD₀ _ _) | exact (show (0:ℝ)≤0 from le_rfl)
  · intro w x
    unfold matrixFiveWeight
    cases third <;> simp [Function.update_of_ne]

/-- The auxiliary weight after separating the nonlocal fine visit. -/
noncomputable def matrixFiveAux {N : ℕ} (F : Pred) (L : Restart N) (back third : Bool) :=
  matrixFiveWeight (logScale N^2) (matrixTheta F N (L.I.from' back))
    (L.I.Bker F.E back L.I.d) (matrixNearPrice L.I F.E back) third

set_option maxHeartbeats 750000 in
/-- The coarse mean for the actual five distinct labels. Near prices
and the full uncapped step matrix are integrated against the same
reference product law; all absolute speeds are restricted only where
the frozen list already requires it. -/
theorem matrix_five_mean {N : ℕ} (F : Pred) (L : Restart N) (back third : Bool)
    (P : Prof) (Bs : ℕ→ℝ) (T pad Cf cf Λ : ℝ)
    (hF : F.Setup (L.I.from' back) P Bs T pad Cf cf N) (hL : L.Ok F Λ)
    (hpad : scTau N≤pad/2) (Dn : ℝ) (hn : 0≤Dn)
    (hNear : ∀ z,∫⁻ w,ENNReal.ofReal (matrixNearPrice L.I F.E back z w)
      ∂RepulsiveChaos.markLaw F.E.f (L.I.from' back)≤ENNReal.ofReal Dn) :
    let s := L.I.from' back
    let μ := RepulsiveChaos.markLaw F.E.f s
    let U := matrixFiveAux F L back third
    Measurable U ∧ (∀ w,0≤U w) ∧ (∀ w (x : Pos),U (Function.update w 1 (x,(w 1).2))=U w) ∧
    (∫⁻ w,(arr_probe_coarse N F s L.I.b L.T' (fun _ : Fin 5→Phase=>True)).indicator
      (fun w=>ENNReal.ofReal (U w)) w ∂(Measure.pi fun _ : Fin 5=>μ))≤
      ENNReal.ofReal ((16*coarseMassK Cf cf*(8000+400*(1+Cf)))*scTau N*scRf N^2*logScale N^2) *
      ENNReal.ofReal ((32*coarseMassK Cf cf+1)*charge N*scTau N^2*logScale N) *
      ENNReal.ofReal ((256*coarseMassK Cf cf+8)*logScale N*charge N)*ENNReal.ofReal Dn := by
  intro s μ U
  letI : IsProbabilityMeasure μ := (dns_markLaw_facts hF.env.data.toDensData s
    ⟨by linarith [hF.ok.start,hF.mem.1,hF.env.data.pad_pos],by linarith [hF.ok.stop,hF.mem.2,hF.env.data.pad_pos]⟩).1
  let A := matrixCoarseWeight F N s Cf
  let B := matrixTheta F N s
  let C := L.I.Bker F.E back L.I.d
  let D := matrixNearPrice L.I F.E back
  obtain ⟨hAm,hA₀,hAmean⟩ := matrix_coarse_weight_facts s P Bs T pad Cf cf hF hpad (μ:=μ) rfl
  obtain ⟨hBm,hB₀,hBmean⟩ := matrix_theta_facts s P Bs T pad Cf cf hF hpad (μ:=μ) rfl
  obtain ⟨hCm,hC₀,hCs,hCmean⟩ := matrix_step_kernel_facts L back P Bs T pad Cf cf Λ hF hL hpad (μ:=μ) rfl
  have ht : L.I.InTime F.E.T := ⟨hF.ok.start.trans hL.start,hL.order,hL.suffix.trans (hL.stop.trans hF.ok.stop),hL.len⟩
  have hDm := matrix_near_price_meas L.I F.E back hF.env ht
  have hh : 0<L.I.h := by
    obtain ⟨ht,hth,_,_,_,_⟩ := pth_prop_time hF.two L hL.level
    exact ht.trans_le hth
  have hD₀ := matrix_near_price_nonneg L.I F.E back hh hL.order
  obtain ⟨hUm,hU₀,hU'⟩ := matrix_five_weight_facts (logScale N^2) B C D third
    hBm hCm hDm hB₀ (fun z w=>(hC₀ z w).1) hD₀
  refine ⟨hUm,hU₀,hU',?_⟩
  have H := matrix_tree_five_mean μ (fun z w=>ENNReal.ofReal (A z w)) (fun z w=>ENNReal.ofReal (B z w))
    (fun z w=>ENNReal.ofReal (C z w)) (fun z w=>ENNReal.ofReal (D z w))
    hAm.ennreal_ofReal hBm.ennreal_ofReal hCm.ennreal_ofReal hDm.ennreal_ofReal _ _ _ _
    hAmean hBmean hCmean hNear third
  refine (lintegral_mono (g:=fun w : Fin 5→Phase=>ENNReal.ofReal (A (w 0) (w 1))*ENNReal.ofReal (B (w 0) (w 2))*
    ENNReal.ofReal (C (w (if third then 2 else 0)) (w 3))*ENNReal.ofReal (D (w 3) (w 4))) ?_).trans H
  intro w
  let G := arr_probe_coarse N F s L.I.b L.T' (fun _ : Fin 5→Phase=>True)
  change G.indicator (fun w=>ENNReal.ofReal (U w)) w≤_
  by_cases hg : w∈G
  swap
  · rw [indicator_of_notMem hg]; exact bot_le
  rw [indicator_of_mem hg]
  by_cases hspeed : ‖(w 0).2‖≤logScale N^2 ∧ ‖(w 1).2‖≤logScale N^2
  swap
  · simp [U,matrixFiveAux,matrixFiveWeight,hspeed]
  have hA : A (w 0) (w 1)=1 := matrix_coarse_weight_dom s P Bs T pad Cf cf hF hpad L.I.b L.T' w hg hspeed.1 hspeed.2
  change ENNReal.ofReal (U w)≤ENNReal.ofReal (A (w 0) (w 1))*ENNReal.ofReal (B (w 0) (w 2))*ENNReal.ofReal (C (w (if third then 2 else 0)) (w 3))*ENNReal.ofReal (D (w 3) (w 4))
  rw [hA,ENNReal.ofReal_one,one_mul]
  change ENNReal.ofReal (matrixFiveWeight (logScale N^2) B C D third w)≤_
  unfold matrixFiveWeight
  rw [ite_eq_left hspeed,ENNReal.ofReal_mul (mul_nonneg (hB₀ _ _) (hC₀ _ _).1),ENNReal.ofReal_mul (hB₀ _ _)]

end ChaosF.Proofs
