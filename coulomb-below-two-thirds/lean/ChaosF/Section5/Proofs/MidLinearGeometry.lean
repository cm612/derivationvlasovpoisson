module
public import ChaosF.Section5.Proofs.MidPositiveColumnBound

@[expose] public section
namespace ChaosF.Proofs
open S5 Finset Classical Set MeasureTheory

structure MidLinearGeometry {N : ℕ} (μ : Measure Phase) (W H : Phase→Phase→ℝ)
    (C : Phase→Phase→Phase×ℝ) (S : Finset (Fin N)) (c : Fin N→Bool)
    (J Γ B D₂ : ℝ) (w : Config N) : Prop where
  row : ∀ j∈S,∑ i∈S.erase j,W (w j) (w i)≤J
  gram : ∀ i∈S,∑ j∈S,visitGram μ N H (w i) (w j)≤Γ
  cap : ∀ i∈S,‖midPartRow C c w i‖≤B
  square : ∑ i∈S,‖midPartRow C c w i‖^2≤D₂

theorem mid_linear_geometry_meas {N : ℕ} (μ : Measure Phase) [IsProbabilityMeasure μ] (W H : Phase→Phase→ℝ)
    (C : Phase→Phase→Phase×ℝ) (hW : Measurable (Function.uncurry W))
    (hH : Measurable (Function.uncurry H)) (hC : Measurable (Function.uncurry C))
    (S : Finset (Fin N)) (c : Fin N→Bool) (J Γ B D₂ : ℝ) :
    MeasurableSet {w | MidLinearGeometry μ W H C S c J Γ B D₂ w} := by
  have hGm : Measurable (fun p : (Phase×Phase)×Phase=>H p.1.1 p.2*H p.1.2 p.2) :=
    (hH.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
      (hH.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have hV : Measurable (Function.uncurry (visitGram μ N H)) := measurable_const.mul hGm.stronglyMeasurable.integral_prod_right'.measurable
  have hm (f : Phase→Phase→ℝ) (hf : Measurable (Function.uncurry f)) (i j : Fin N) :
      Measurable (fun w : Config N=>f (w i) (w j)) :=
    by
      have hm : Measurable (fun w : Config N=>(w i,w j)) := (measurable_pi_apply i).prodMk (measurable_pi_apply j)
      exact hf.comp hm
  have hrow (i : Fin N) : Measurable (fun w : Config N=>∑ j∈S.erase i,W (w i) (w j)) :=
    Finset.measurable_sum _ fun j _=>hm W hW i j
  have hgram (i : Fin N) : Measurable (fun w : Config N=>∑ j∈S,visitGram μ N H (w i) (w j)) :=
    Finset.measurable_sum _ fun j _=>hm _ hV i j
  have hcap (i : Fin N) : Measurable (fun w : Config N=>‖midPartRow C c w i‖) := (mid_part_row_meas C hC c i).norm
  have hsq : Measurable (fun w : Config N=>∑ i∈S,‖midPartRow C c w i‖^2) :=
    Finset.measurable_sum _ fun i _=>(hcap i).pow_const 2
  have h₁ : MeasurableSet {w : Config N | ∀ i∈S,∑ j∈S.erase i,W (w i) (w j)≤J} := by
    rw [show {w : Config N | ∀ i∈S,∑ j∈S.erase i,W (w i) (w j)≤J}=
      ⋂ i∈S,{w : Config N | ∑ j∈S.erase i,W (w i) (w j)≤J} by ext w; simp]
    exact MeasurableSet.iInter fun i=>MeasurableSet.iInter fun hi=>measurableSet_le (hrow i) measurable_const
  have h₂ : MeasurableSet {w : Config N | ∀ i∈S,∑ j∈S,visitGram μ N H (w i) (w j)≤Γ} := by
    rw [show {w : Config N | ∀ i∈S,∑ j∈S,visitGram μ N H (w i) (w j)≤Γ}=
      ⋂ i∈S,{w : Config N | ∑ j∈S,visitGram μ N H (w i) (w j)≤Γ} by ext w; simp]
    exact MeasurableSet.iInter fun i=>MeasurableSet.iInter fun hi=>measurableSet_le (hgram i) measurable_const
  have h₃ : MeasurableSet {w : Config N | ∀ i∈S,‖midPartRow C c w i‖≤B} := by
    rw [show {w : Config N | ∀ i∈S,‖midPartRow C c w i‖≤B}=
      ⋂ i∈S,{w : Config N | ‖midPartRow C c w i‖≤B} by ext w; simp]
    exact MeasurableSet.iInter fun i=>MeasurableSet.iInter fun hi=>measurableSet_le (hcap i) measurable_const
  have h₄ : MeasurableSet {w : Config N | ∑ i∈S,‖midPartRow C c w i‖^2≤D₂} := measurableSet_le hsq measurable_const
  have he : {w | MidLinearGeometry μ W H C S c J Γ B D₂ w} =
      {w : Config N | ∀ i∈S,∑ j∈S.erase i,W (w i) (w j)≤J} ∩
      {w : Config N | ∀ i∈S,∑ j∈S,visitGram μ N H (w i) (w j)≤Γ} ∩
      {w : Config N | ∀ i∈S,‖midPartRow C c w i‖≤B} ∩
      {w : Config N | ∑ i∈S,‖midPartRow C c w i‖^2≤D₂} := by
    ext w
    change MidLinearGeometry μ W H C S c J Γ B D₂ w↔_
    simp only [Set.mem_inter_iff,Set.mem_setOf_eq]
    exact ⟨fun h=>⟨⟨⟨h.row,h.gram⟩,h.cap⟩,h.square⟩,fun h=>⟨h.1.1.1,h.1.1.2,h.1.2,h.2⟩⟩
  rw [he]; exact ((h₁.inter h₂).inter h₃).inter h₄

end ChaosF.Proofs
