module

public import ChaosF.Final.Proofs.ThcTrans
public import ChaosF.Final.Proofs.ThcStopA

/-! # Stop removal, part B: the flow identity, the time mesh and the union bound over the mesh (`thc_` prefix).

`thc_flow_eq_particle`: on the good set the `K`-flow of the stop-time transfer is the Newton flow (uniqueness of entire
solutions, `bf_flow_general`). `thc_mesh_cover`: every time of `[0,T]` is within `N^(-10)` after a mesh point.
`thc_mesh_union`: the union bound over the mesh, with the likelihood transfer at each mesh time. -/

@[expose] public section

namespace ChaosF

open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology

/-- On the good set the `K`-flow is the Newton flow. -/
theorem thc_flow_eq_particle {ζ : ℝ → ℝ} {β : ℝ} {N : ℕ} (hN : 1 ≤ N)
    (hK : General.FlowKernel (coreForce ζ (coreRadius β N))) (Z : Config N) (hZ : Z ∈ goodInitial ζ β) (t : ℝ) :
    General.flow (coreForce ζ (coreRadius β N)) t Z = particleFlow ζ β t Z := by
  have hZK : Z ∈ General.goodInitial (coreForce ζ (coreRadius β N)) := by
    obtain ⟨γ, hγ⟩ := hZ
    exact ⟨γ, hγ⟩
  obtain ⟨γK, -, huniq⟩ := (ChaosF.BarrierProofs.bf_flow_general _ hK N hN).2.2.1 Z hZK
  have h1 : General.flow (coreForce ζ (coreRadius β N)) t Z = γK t := by
    unfold General.flow
    rw [dif_pos hZK, huniq _ (Classical.choose_spec hZK)]
  have h2 : particleFlow ζ β t Z = γK t := by
    have hfl : particleFlow ζ β t Z = Classical.choose hZ t := by
      unfold particleFlow
      rw [dif_pos hZ]
    rw [hfl, huniq (Classical.choose hZ) (Classical.choose_spec hZ)]
  rw [h1, h2]

/-- The mesh spacing `N^(-10)`. -/
noncomputable def thc_d (N : ℕ) : ℝ := (N : ℝ) ^ (-10 : ℝ)

lemma thc_d_pos {N : ℕ} (hN : 1 ≤ N) : 0 < thc_d N := by
  unfold thc_d
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  exact Real.rpow_pos_of_pos hN0 _

/-- The observation mesh `{l N^(-10) : 0 ≤ l ≤ ⌊T N^10⌋}`. -/
noncomputable def thc_mesh (T : ℝ) (N : ℕ) : Finset ℝ :=
  open Classical in
  (Finset.range (⌊T / thc_d N⌋₊ + 1)).image (fun l : ℕ => (l : ℝ) * thc_d N)

lemma thc_mesh_sub {T : ℝ} (hT : 0 ≤ T) {N : ℕ} (hN : 1 ≤ N) :
    ∀ s ∈ thc_mesh T N, s ∈ Icc 0 T := by
  intro s hs
  unfold thc_mesh at hs
  obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hs
  have hd := thc_d_pos hN
  have hlT : l ≤ ⌊T / thc_d N⌋₊ := Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)
  have h1 : (l : ℝ) ≤ T / thc_d N :=
    (Nat.cast_le.2 hlT).trans (Nat.floor_le (div_nonneg hT hd.le))
  have h2 : (l : ℝ) * thc_d N ≤ T := (le_div_iff₀ hd).1 h1
  exact ⟨mul_nonneg (Nat.cast_nonneg l) hd.le, h2⟩

lemma thc_mesh_cover {T : ℝ} (hT : 0 ≤ T) {N : ℕ} (hN : 1 ≤ N) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∃ s ∈ thc_mesh T N, s ∈ Icc 0 t ∧ t - s ≤ thc_d N := by
  have hd := thc_d_pos hN
  set d := thc_d N with hdd
  set l := ⌊t / d⌋₊ with hl
  have hs : (l : ℝ) * d ≤ t := (le_div_iff₀ hd).mp (Nat.floor_le (div_nonneg ht.1 hd.le))
  have hlt : t / d < (l : ℝ) + 1 := Nat.lt_floor_add_one (t / d)
  have hlt' : t < ((l : ℝ) + 1) * d := (div_lt_iff₀ hd).mp hlt
  have hmem : l ∈ Finset.range (⌊T / d⌋₊ + 1) := by
    apply Finset.mem_range.2
    have hle : t / d ≤ T / d := (div_le_div_iff_of_pos_right hd).2 ht.2
    have := Nat.floor_le_floor hle
    omega
  refine ⟨(l : ℝ) * d, ?_, ⟨mul_nonneg (Nat.cast_nonneg l) hd.le, hs⟩, ?_⟩
  · unfold thc_mesh
    exact Finset.mem_image.2 ⟨l, hmem, rfl⟩
  · nlinarith

lemma thc_mesh_card {T : ℝ} (hT : 0 ≤ T) {N : ℕ} (hN : 1 ≤ N) :
    ((thc_mesh T N).card : ℝ) ≤ T * (N : ℝ) ^ 10 + 1 := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hd := thc_d_pos hN
  have hinv : thc_d N = ((N : ℝ) ^ 10)⁻¹ := by
    unfold thc_d
    rw [← Real.rpow_natCast, Real.rpow_neg hN0.le]
    norm_num
  have hc : (thc_mesh T N).card ≤ ⌊T / thc_d N⌋₊ + 1 := by
    unfold thc_mesh
    exact (Finset.card_image_le).trans (by simp)
  have hc' : ((thc_mesh T N).card : ℝ) ≤ T / thc_d N + 1 := by
    have h1 : ((thc_mesh T N).card : ℝ) ≤ ((⌊T / thc_d N⌋₊ + 1 : ℕ) : ℝ) := Nat.cast_le.2 hc
    have h2 : ((⌊T / thc_d N⌋₊ : ℕ) : ℝ) ≤ T / thc_d N := Nat.floor_le (div_nonneg hT hd.le)
    push_cast at h1
    linarith
  have hTd : T / thc_d N = T * (N : ℝ) ^ 10 := by
    rw [hinv, div_inv_eq_mul]
  linarith

/-- The polynomial factor is paid by the confidence `exp(b p)`, `p = N^(100315 η)`. -/
theorem thc_poly_paid (mt : ℕ) (b : ℝ) (hb : 0 < b) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, (N : ℝ) ^ mt ≤ Real.exp (b * likelihoodScale N) := by
  let γ : ℝ := 100315 * eta
  have hγ : 0 < γ := by dsimp [γ, eta]; norm_num
  have hpow := (isLittleO_rpow_exp_pos_mul_atTop ((mt : ℝ) / γ) hb).comp_tendsto (tendsto_rpow_atTop hγ)
  have he := hpow.bound (c := 1) (by norm_num)
  have hnat : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have he' := hnat.eventually he
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (he'.and (eventually_ge_atTop 1))
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨hh, hn⟩ := hN₀ N hN
  have hn' : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  change ‖((N : ℝ) ^ γ) ^ ((mt : ℝ) / γ)‖ ≤ 1 * ‖Real.exp (b * (N : ℝ) ^ γ)‖ at hh
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul,
    ← Real.rpow_mul hn'.le, show γ * ((mt : ℝ) / γ) = (mt : ℝ) by field_simp, Real.rpow_natCast] at hh
  unfold likelihoodScale
  exact hh

/-- Union bound over the mesh: each mesh time contributes the likelihood transfer `e^{B p}` times the tail
`3 e^{-(B+4) p}` of the bad set `A s`; the mesh has at most `T N^10 + 1` points. -/
theorem thc_mesh_union {γ T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : ThermalData γ T pad C c f) {ζ : ℝ → ℝ}
    (hζ : Cutoff ζ) {β : ℝ} {N : ℕ} (hN : 1 ≤ N) (B : ℝ) (hB : 0 < B) (A : ℝ → Set (Config N))
    (hbad : ∀ s ∈ Icc 0 T, productLaw f s N (A s) ≤
      ENNReal.ofReal (3 * Real.exp (-((B + 4) * likelihoodScale N)))) :
    productLaw f 0 N {Z₀ | ∃ s ∈ thc_mesh T N,
        s ≤ General.stopTime (coreForce ζ (coreRadius β N)) f T (B * likelihoodScale N) Z₀ ∧
        General.flow (coreForce ζ (coreRadius β N)) s Z₀ ∈ A s} ≤
      ENNReal.ofReal (((thc_mesh T N).card : ℝ) * (3 * Real.exp (-(4 * likelihoodScale N)))) := by
  have hT := hf.T_pos
  have hε : 0 < coreRadius β N := Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < N by omega)) _
  have hp : 0 < likelihoodScale N := by unfold likelihoodScale; exact Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < N by omega)) _
  have hH : 0 < B * likelihoodScale N := mul_pos hB hp
  have hsub : {Z₀ | ∃ s ∈ thc_mesh T N,
        s ≤ General.stopTime (coreForce ζ (coreRadius β N)) f T (B * likelihoodScale N) Z₀ ∧
        General.flow (coreForce ζ (coreRadius β N)) s Z₀ ∈ A s} ⊆
      ⋃ s ∈ thc_mesh T N, {Z₀ | s ≤ General.stopTime (coreForce ζ (coreRadius β N)) f T (B * likelihoodScale N) Z₀ ∧
        General.flow (coreForce ζ (coreRadius β N)) s Z₀ ∈ A s} := by
    intro Z hZ
    obtain ⟨s, hs, hle⟩ := hZ
    exact Set.mem_biUnion hs hle
  have hone : ∀ s ∈ thc_mesh T N,
      productLaw f 0 N {Z₀ | s ≤ General.stopTime (coreForce ζ (coreRadius β N)) f T (B * likelihoodScale N) Z₀ ∧
        General.flow (coreForce ζ (coreRadius β N)) s Z₀ ∈ A s} ≤
      ENNReal.ofReal (3 * Real.exp (-(4 * likelihoodScale N))) := by
    intro s hs
    have ht := thc_mesh_sub hT.le hN s hs
    have htr := thc_likelihood_transfer hf hζ hε hH hN ht (A s)
    refine htr.trans ?_
    have hb := hbad s ht
    calc ENNReal.ofReal (Real.exp (B * likelihoodScale N)) * productLaw f s N (A s)
        ≤ ENNReal.ofReal (Real.exp (B * likelihoodScale N)) *
            ENNReal.ofReal (3 * Real.exp (-((B + 4) * likelihoodScale N))) := by gcongr
      _ = ENNReal.ofReal (3 * Real.exp (-(4 * likelihoodScale N))) := by
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← mul_assoc, mul_comm (Real.exp _) 3, mul_assoc,
            ← Real.exp_add]
          congr 2
          ring
  calc productLaw f 0 N {Z₀ | ∃ s ∈ thc_mesh T N,
        s ≤ General.stopTime (coreForce ζ (coreRadius β N)) f T (B * likelihoodScale N) Z₀ ∧
        General.flow (coreForce ζ (coreRadius β N)) s Z₀ ∈ A s}
      ≤ productLaw f 0 N (⋃ s ∈ thc_mesh T N, {Z₀ | s ≤ General.stopTime (coreForce ζ (coreRadius β N)) f T
          (B * likelihoodScale N) Z₀ ∧ General.flow (coreForce ζ (coreRadius β N)) s Z₀ ∈ A s}) :=
        measure_mono hsub
    _ ≤ ∑ s ∈ thc_mesh T N, productLaw f 0 N {Z₀ | s ≤ General.stopTime (coreForce ζ (coreRadius β N)) f T
          (B * likelihoodScale N) Z₀ ∧ General.flow (coreForce ζ (coreRadius β N)) s Z₀ ∈ A s} :=
        measure_biUnion_finset_le _ _
    _ ≤ ∑ _s ∈ thc_mesh T N, ENNReal.ofReal (3 * Real.exp (-(4 * likelihoodScale N))) :=
        Finset.sum_le_sum hone
    _ = ENNReal.ofReal (((thc_mesh T N).card : ℝ) * (3 * Real.exp (-(4 * likelihoodScale N)))) := by
        rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (by positivity)]

end ChaosF
