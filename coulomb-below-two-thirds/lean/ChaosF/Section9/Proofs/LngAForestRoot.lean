module

public import ChaosF.Gen.DensBasicE
public import ChaosF.Section9.Proofs.LngAForestGrid
public import ChaosF.Section9.Proofs.LngAVelMass

/-! # Part F, Section 9: measurable forest root tests and their conditional mass -/

@[expose] public section

namespace ChaosF.Proofs

open S3 S9 VisitTest MeasureTheory Set
open scoped ENNReal

def lngA_froot (ν : Measure Phase) (φ : ℝ → ℝ → Phase → Phase) (t₀ K : ℝ)
    (σ : Finset (VisitTest × ℝ)) : Set (Pos × Phase) :=
  {p | ∃ e ∈ σ, p.2 ∈ toMeasurable ν {z | ∃ u, e.1.Hit φ t₀ K u z} ∧ ‖p.2.2 - p.1‖ ≤ K * e.2}

lemma lngA_froot_meas (ν : Measure Phase) (φ : ℝ → ℝ → Phase → Phase) (t₀ K : ℝ)
    (σ : Finset (VisitTest × ℝ)) : MeasurableSet (lngA_froot ν φ t₀ K σ) := by
  let E (e : VisitTest × ℝ) : Set (Pos × Phase) :=
    {p | p.2 ∈ toMeasurable ν {z | ∃ u, e.1.Hit φ t₀ K u z} ∧ ‖p.2.2 - p.1‖ ≤ K * e.2}
  have heq : lngA_froot ν φ t₀ K σ = ⋃ e ∈ σ, E e := by
    ext p
    simp only [lngA_froot, E, mem_ofPred_eq, mem_iUnion, exists_prop]
  have hE (e : VisitTest × ℝ) : MeasurableSet (E e) := by
    have hvel : Measurable (fun p : Pos × Phase => ‖p.2.2 - p.1‖) := by fun_prop
    exact ((measurableSet_toMeasurable ν _).preimage measurable_snd).inter
      (measurableSet_le hvel measurable_const)
  rw [heq]
  exact Finset.measurableSet_biUnion σ fun e _ => hE e

theorem lngA_froot_mass (T pad Cf cf : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : ℝ → Phase → ℝ), BaseData T pad Cf cf f →
      ∀ (φ : ℝ → ℝ → Phase → Phase), ReferenceFlow T pad f φ →
      ∀ t₀ ∈ Icc 0 T, ∀ H : ℝ, 4 * H ≤ pad / 2 → H ≤ 1 / 21 →
      max 1 Cf * (4 * H) ≤ 1 / 21 → ∀ K : ℝ, 1 ≤ K → ∀ (N m : ℕ), 2 ≤ N →
      H = sc xT N → ∀ σ ⊆ lngA_fgrid φ t₀ N m, (∀ e ∈ σ, 0 < e.2) → ∀ v : Pos,
        let ν := RepulsiveChaos.markLaw f t₀
        ν {z | (v, z) ∈ lngA_froot ν φ t₀ K σ} ≤
          ENNReal.ofReal (C * K ^ 7 * ∑ e ∈ σ, cost e.1 * e.2 ^ 3) := by
  obtain ⟨C, hC, hmass⟩ := lngA_vel_mass T pad Cf cf
  refine ⟨C, hC, ?_⟩
  intro f hf φ hφ t₀ ht H hH4 hH1 hHsmall K hk N m hN hH σ hσ hr v
  subst H
  let ν := RepulsiveChaos.markLaw f t₀
  have htpad : t₀ ∈ paddedWindow T pad := vc_t0_win hf.pad_pos ht
  let _ : IsProbabilityMeasure ν := (dns_markLaw_facts hf.toDensData t₀ htpad).1
  let E (e : VisitTest × ℝ) : Set Phase := {z | ∃ u, e.1.Hit φ t₀ K u z}
  let B (e : VisitTest × ℝ) : Set Phase := {z | ‖z.2 - v‖ ≤ K * e.2}
  let q (e : VisitTest × ℝ) := C * K ^ 7 * (cost e.1 * e.2 ^ 3)
  have hgrid (e : VisitTest × ℝ) (he : e ∈ σ) :
      lngA_GridOk φ t₀ (sc xT N) N (m + 1) e.1 :=
    lngA_long_grid_mem_ok (Finset.mem_product.mp (hσ he)).1
  have hB (e : VisitTest × ℝ) : MeasurableSet (B e) :=
    measurableSet_le (by fun_prop : Measurable fun z : Phase => ‖z.2 - v‖) measurable_const
  have hE (e : VisitTest × ℝ) (he : e ∈ σ) : ν (toMeasurable ν (E e) ∩ B e) ≤ ENNReal.ofReal (q e) := by
    rw [Measure.measure_toMeasurable_inter (hB e) (measure_ne_top ν (E e)), inter_comm]
    have h := hmass f hf φ hφ t₀ ht (sc xT N) hH4 hH1 hHsmall K hk N (m + 1) hN
      e.1 (hgrid e he) v (K * e.2) (mul_nonneg (zero_le_one.trans hk) (hr e he).le)
    refine h.trans_eq ?_
    congr 1
    dsimp [q]
    ring
  have hq (e : VisitTest × ℝ) (he : e ∈ σ) : 0 ≤ q e := by
    obtain ⟨hl, hu, _⟩ := lngA_grid_ok_facts hN (hgrid e he)
    have he0 := (hr e he).le
    have hk0 := zero_le_one.trans hk
    dsimp [q, cost]
    positivity
  have heq : {z | (v, z) ∈ lngA_froot ν φ t₀ K σ} = ⋃ e ∈ σ, toMeasurable ν (E e) ∩ B e := by
    ext z
    simp only [lngA_froot, E, B, mem_ofPred_eq, mem_iUnion, mem_inter_iff, exists_prop]
  change ν {z | (v, z) ∈ lngA_froot ν φ t₀ K σ} ≤ _
  rw [heq]
  calc
    _ ≤ ∑ e ∈ σ, ν (toMeasurable ν (E e) ∩ B e) := measure_biUnion_finset_le _ _
    _ ≤ ∑ e ∈ σ, ENNReal.ofReal (q e) := Finset.sum_le_sum hE
    _ = ENNReal.ofReal (∑ e ∈ σ, q e) := (ENNReal.ofReal_sum_of_nonneg hq).symm
    _ = _ := by simp only [q, Finset.mul_sum]

end ChaosF.Proofs
