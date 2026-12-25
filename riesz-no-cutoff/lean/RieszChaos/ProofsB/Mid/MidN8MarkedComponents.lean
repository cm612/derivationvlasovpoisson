module
public import RieszChaos.ProofsB.Mid.MidN8ForceBudget
public import RieszChaos.ProofsB.Mid.MidN8ShiftedRows
public import RieszChaos.ProofsB.Mid.MidN8ImpulseDerivativeFacts
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.Proofs MeasureTheory Finset Set
open scoped ENNReal
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 3000000
/-- Measurable physical complement and marked-force components,
with the pointwise budget, before introducing any coefficient rows. -/
theorem mid_N8_marked_components {α T : ℝ} {f : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase}
    (hαR : IsRieszExponent α) (hb : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    {CE : ℝ} {s : ℝ} (hs : s∈profileTimeInterval T)
    (HE : ∀ x : Pos,‖rieszField α f s x‖≤CE) {N : ℕ} (hN : 0<N)
    (i j k : Fin N) (hij : i≠j) (hik : i≠k) (hjk : j≠k) (srcK : Bool) :
    let S : Finset (Fin N) := {i,j,k}
    let E (Z : Config N) := rieszField α f s (position (Z (if srcK then k else i)))
    let U (Z : Config N) := (N:ℝ)⁻¹•∑ m∈Finset.univ \ S,(rieszKernel α (position (Z (if srcK then k else i))-position (Z m))-E Z)
    let J (Z : Config N) := ENNReal.ofReal ‖rieszKernel α (position (Z (if srcK then k else i))-position (Z j))‖
    let K (Z : Config N) := ENNReal.ofReal ‖rieszKernel α (position (Z i)-position (Z k))‖
    let Δ (Z : Config N) := rieszAcceleration α Z (if srcK then k else i)-E Z
    Measurable U ∧ Measurable J ∧ Measurable K ∧
    (∀ Z,ENNReal.ofReal ‖Δ Z‖≤ENNReal.ofReal ‖U Z‖+(N:ℝ≥0∞)⁻¹*(J Z+K Z+ENNReal.ofReal (3*CE))) := by
  intro S E U J K Δ
  have hδ (Z : Config N) : ENNReal.ofReal ‖Δ Z‖≤ENNReal.ofReal ‖U Z‖+
      (N:ℝ≥0∞)⁻¹*(J Z+K Z+ENNReal.ofReal (3*CE)) := by
    have hn : 0<(N:ℝ) := by exact_mod_cast hN
    have hsplit : Δ Z=U Z+(N:ℝ)⁻¹•(rieszKernel α (position (Z (if srcK then k else i))-position (Z j))+
        rieszKernel α (position (Z (if srcK then k else i))-position (Z (if srcK then i else k)))-3•E Z) := by
      cases srcK
      · exact mid_N8_force_split_triple Z i j k hij hik hjk
      · have H := mid_N8_force_split_triple (α:=α) (f:=f) (s:=s) Z k j i hjk.symm hik.symm hij.symm
        have he : ({k,j,i} : Finset (Fin N))=S := by ext m; simp [S]; tauto
        dsimp only at H
        rw [he] at H
        exact H
    have he (Z : Config N) : ‖rieszKernel α (position (Z (if srcK then k else i))-position (Z (if srcK then i else k)))‖=
        ‖rieszKernel α (position (Z i)-position (Z k))‖ := by
      cases srcK
      · rfl
      · change ‖rieszKernel α (position (Z k)-position (Z i))‖=_
        rw [show position (Z k)-position (Z i)=-(position (Z i)-position (Z k)) by abel,pr_norm_riesz_neg]
    have H := mid_force_norm_budget hN (U Z)
      (rieszKernel α (position (Z (if srcK then k else i))-position (Z j)))
      (rieszKernel α (position (Z (if srcK then k else i))-position (Z (if srcK then i else k))))
      (E Z) (Δ Z) (HE (position (Z (if srcK then k else i)))) hsplit
    rw [he] at H
    exact H
  have hEm : Measurable E := (inddb_rieszField_meas hαR hb hframe hs).comp (measurable_fst.comp (measurable_pi_apply _))
  have hUm : Measurable U := by
    change Measurable ((N:ℝ)⁻¹ • (fun Z : Config N=>∑ m∈Finset.univ \ S,(rieszKernel α (position (Z (if srcK then k else i))-position (Z m))-E Z)))
    apply Measurable.const_smul
    exact Finset.measurable_sum _ (fun m _=>((pr_rieszKernel_measurable α).comp
      ((measurable_fst.comp (measurable_pi_apply _)).sub (measurable_fst.comp (measurable_pi_apply m)))).sub hEm)
  have hJm : Measurable J := ((pr_rieszKernel_measurable α).comp
    ((measurable_pi_apply (if srcK then k else i)).fst.sub (measurable_pi_apply j).fst)).norm.ennreal_ofReal
  have hKm : Measurable K := ((pr_rieszKernel_measurable α).comp
    ((measurable_pi_apply i).fst.sub (measurable_pi_apply k).fst)).norm.ennreal_ofReal
  exact ⟨hUm,hJm,hKm,hδ⟩
end RieszChaos.ProofsB
