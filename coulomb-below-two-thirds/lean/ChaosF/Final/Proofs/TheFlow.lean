module

public import ChaosF.Final.Proofs.TheSetup
public import RepulsiveChaos.Final.Example.VlasovFlow

/-! # Characteristics, the datum along them, and the Vlasov flow for a general datum `g`

Copies of `ex_tail`, `ex_f_eq` (`DatumJets.lean`) and `vlasov_flow_jet_of`, `vlasov_flow_jet` (`VlasovFlow.lean`) with
`ExSetup f φ` replaced by `TheSetup g f φ`; only `hS.sol`, `hS.char`, `hS.datum` are used. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set RepulsiveChaos RepulsiveChaos.ExampleSplit
open scoped ContDiff

/-- `f_t(z) = g(φ_{0,t} z)`. -/
theorem the_f_eq {g : Phase → ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} (hS : TheSetup g f φ) (t : ℝ)
    (z : Phase) : f t z = g (φ 0 t z) := by
  rw [← hS.datum, CoulombCutoff.vpSolution_comp_characteristic (Or.inl rfl) hS.sol hS.char 0 t z]

/-- Characteristics do not shrink too fast: `‖z‖ ≤ A (‖φ_{0,t} z‖ + 1)` on `[-1,2]`. -/
theorem the_tail {g : Phase → ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} (hS : TheSetup g f φ)
    (hM : MS f φ 1) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ t ∈ I2, ∀ z : Phase, ‖z‖ ≤ A * (‖φ 0 t z‖ + 1) := by
  obtain ⟨C, hC⟩ := hM
  have h0 : (0 : ℝ) ∈ I2 := by norm_num [I2]
  obtain ⟨-, hφ⟩ := hC 0 h0
  have hcont := CoulombCutoff.IsVlasovCharacteristic.continuous (Or.inl rfl) hS.sol hS.char
  have hg : Continuous (fun t : ℝ => φ t 0 0) :=
    hcont.comp (continuous_id.prodMk (continuous_const.prodMk continuous_const))
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    hg.continuousOn
  refine ⟨1 + |K| + |C|, ?_, fun t ht z => ?_⟩
  · have := abs_nonneg K
    have := abs_nonneg C
    linarith
  obtain ⟨hsm, hbd⟩ := hφ t ht
  have hlip : ∀ w, ‖φ t 0 w - φ t 0 0‖ ≤ C * ‖w - 0‖ := fun w =>
    Convex.norm_image_sub_le_of_norm_fderiv_le (f := φ t 0) (s := univ)
      (fun x _ => (hsm.differentiable one_ne_zero) x)
      (fun x _ => by
        rw [← norm_iteratedFDeriv_one]
        exact hbd 1 le_rfl le_rfl x)
      convex_univ (mem_univ w) (mem_univ 0)
  have hz : φ t 0 (φ 0 t z) = z := by
    rw [CoulombCutoff.IsVlasovCharacteristic.comp (Or.inl rfl) hS.sol hS.char t 0 t z,
      hS.char.self]
  have h1 := hlip (φ 0 t z)
  rw [hz, sub_zero] at h1
  have hKt : ‖φ t 0 0‖ ≤ K := hK t ht
  have h2 : ‖z‖ ≤ ‖z - φ t 0 0‖ + ‖φ t 0 0‖ := by
    have := norm_add_le (z - φ t 0 0) (φ t 0 0)
    simpa using this
  have hw := norm_nonneg (φ 0 t z)
  have hCw : C * ‖φ 0 t z‖ ≤ |C| * ‖φ 0 t z‖ := mul_le_mul_of_nonneg_right (le_abs_self C) hw
  nlinarith [abs_nonneg K, abs_nonneg C, le_abs_self K, mul_nonneg (abs_nonneg K) hw,
    mul_nonneg (abs_nonneg C) hw]

/-- (F6) The Vlasov flow of the clamped field, reindexed by the compact time square (copy of `vlasov_flow_jet_of`). -/
theorem the_vlasov_flow_jet {g : Phase → ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} (hS : TheSetup g f φ)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) {m : ℕ} (hm : 1 ≤ m)
    (hE : JetH unitW β m Pos (fun t : TI => E f t)) :
    JetH unitW β m Phase (fun p : TI × TI => φ p.1 p.2) := by
  let c : ℝ→TI := fun t=>⟨max (-1) (min 2 t),CoulombCutoff.clamp_mem_Icc (by norm_num) t⟩
  have hc : Continuous c := Continuous.subtype_mk (by fun_prop) _
  have hG := flow_jet_ops.reindex m hE hc
  have hG' : JetH unitW β m Pos (CoulombCutoff.clampedSelfField 1 f (-1) 2) := by
    have he : (fun t x=>E f (c t) x)=CoulombCutoff.clampedSelfField 1 f (-1) 2 := by
      funext t x
      simp only [c,E,CoulombCutoff.clampedSelfField]
    rw [he] at hG
    exact hG
  let F := CoulombCutoff.vlasovField (CoulombCutoff.clampedSelfField 1 f (-1) 2)
  let L := (ContinuousLinearMap.inl ℝ Pos Pos).comp (ContinuousLinearMap.snd ℝ Pos Pos)
  have hvel : JetH unitW β m Phase (fun (_ : ℝ) y=>L y) := flow_jet_ops.linear hβ0 hm L
  have hpos : JetH unitW β m Pos (fun t (y : Phase)=>CoulombCutoff.clampedSelfField 1 f (-1) 2 t y.1) := by
    simpa using flow_jet_ops.affine hβ0 m (ContinuousLinearMap.fst ℝ Pos Pos) 0 hG'
  have hForce := flow_jet_ops.postcomp m (ContinuousLinearMap.inr ℝ Pos Pos) hpos
  have hF : JetH unitW β m Phase F := by
    have h := flow_jet_ops.add m hvel hForce
    have he : (fun t (z : Phase)=>L z+ContinuousLinearMap.inr ℝ Pos Pos (CoulombCutoff.clampedSelfField 1 f (-1) 2 t z.1))=F := by
      funext t z
      simp [L,F,CoulombCutoff.vlasovField]
    rw [he] at h
    exact h
  obtain ⟨ψ,hψ,_⟩ := hS.sol.exists_clampedFlow (a:=(-1)) (b:=2) (by norm_num)
  let S : Set (ℝ×ℝ) := Icc (-1) 2 ×ˢ Icc (-1) 2
  have hSc : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hJ := flow_jet_of flow_jet_ops hβ0 hβ1 m hm hF hψ S hSc.isBounded
  let q : TI×TI→S := fun p=>⟨(p.1,p.2),p.1.2,p.2.2⟩
  have hq : Continuous q :=
    Continuous.subtype_mk ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)) _
  have hh := flow_jet_ops.reindex m hJ hq
  have he : (fun (p : TI×TI) y=>ψ (q p).1.1 (q p).1.2 y)=(fun p y=>φ p.1 p.2 y) := by
    funext p y
    exact congrFun (hS.char.eq_of_clampedFlow hS.sol hψ p.1.2 p.2.2).symm y
  rw [he] at hh
  exact hh

end ChaosF.Proofs
