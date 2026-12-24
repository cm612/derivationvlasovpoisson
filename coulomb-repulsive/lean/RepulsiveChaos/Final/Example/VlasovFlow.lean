module

public import RepulsiveChaos.Final.Example.FlowJet
public import RepulsiveChaos.Final.Example.RegDefs
public import CoulombCutoff.Infra.VP.BoundsParts.StagesAux

@[expose] public section
namespace RepulsiveChaos.ExampleSplit
open MeasureTheory Set CoulombCutoff RepulsiveChaos
open scoped ContDiff

/-- (F6) The Vlasov flow of the clamped field, reindexed by the compact
time square; the original characteristics agree on this square. -/
theorem vlasov_flow_jet_of (ops : FlowJetOps) {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} (hS : ExSetup f φ)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) {m : ℕ} (hm : 1 ≤ m)
    (hE : JetH unitW β m Pos (fun t : TI => E f t)) :
    JetH unitW β m Phase (fun p : TI × TI => φ p.1 p.2) := by
  let c : ℝ→TI := fun t=>⟨max (-1) (min 2 t),clamp_mem_Icc (by norm_num) t⟩
  have hc : Continuous c := Continuous.subtype_mk (by fun_prop) _
  have hG := ops.reindex m hE hc
  have hG' : JetH unitW β m Pos (clampedSelfField 1 f (-1) 2) := by
    have he : (fun t x=>E f (c t) x)=clampedSelfField 1 f (-1) 2 := by
      funext t x
      simp only [c,E,clampedSelfField]
    rw [he] at hG
    exact hG
  let F := vlasovField (clampedSelfField 1 f (-1) 2)
  let L := (ContinuousLinearMap.inl ℝ Pos Pos).comp (ContinuousLinearMap.snd ℝ Pos Pos)
  have hvel : JetH unitW β m Phase (fun (_ : ℝ) y=>L y) := ops.linear hβ0 hm L
  have hpos : JetH unitW β m Pos (fun t (y : Phase)=>clampedSelfField 1 f (-1) 2 t y.1) := by
    simpa using ops.affine hβ0 m (ContinuousLinearMap.fst ℝ Pos Pos) 0 hG'
  have hForce := ops.postcomp m (ContinuousLinearMap.inr ℝ Pos Pos) hpos
  have hF : JetH unitW β m Phase F := by
    have h := ops.add m hvel hForce
    have he : (fun t (z : Phase)=>L z+ContinuousLinearMap.inr ℝ Pos Pos (clampedSelfField 1 f (-1) 2 t z.1))=F := by
      funext t z
      simp [L,F,vlasovField]
    rw [he] at h
    exact h
  obtain ⟨ψ,hψ,_⟩ := hS.sol.exists_clampedFlow (a:=(-1)) (b:=2) (by norm_num)
  let S : Set (ℝ×ℝ) := Icc (-1) 2 ×ˢ Icc (-1) 2
  have hSc : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hJ := flow_jet_of ops hβ0 hβ1 m hm hF hψ S hSc.isBounded
  let q : TI×TI→S := fun p=>⟨(p.1,p.2),p.1.2,p.2.2⟩
  have hq : Continuous q :=
    Continuous.subtype_mk ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)) _
  have hh := ops.reindex m hJ hq
  have he : (fun (p : TI×TI) y=>ψ (q p).1.1 (q p).1.2 y)=(fun p y=>φ p.1 p.2 y) := by
    funext p y
    exact congrFun (hS.char.eq_of_clampedFlow hS.sol hψ p.1.2 p.2.2).symm y
  rw [he] at hh
  exact hh

/-- F6, the frozen Vlasov flow statement. -/
theorem vlasov_flow_jet {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} (hS : ExSetup f φ)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) {m : ℕ} (hm : 1 ≤ m)
    (hE : JetH unitW β m Pos (fun t : TI => E f t)) :
    JetH unitW β m Phase (fun p : TI × TI => φ p.1 p.2) :=
  vlasov_flow_jet_of flow_jet_ops hS hβ0 hβ1 hm hE

end RepulsiveChaos.ExampleSplit
