module

public import ChaosF.Gen.DensBasicE
public import ChaosF.Section7.Proofs.StgBdyA
public import ChaosF.Section7.Proofs.StgProbeFixed
public import ChaosF.Section7.Proofs.TclFibre

/-! # Point B0 (3): the mass of the fixed-time event (Job STG, bdybrief B2 (i))

`stg_fix_mass`: with one mark fixed at `w₀`, the other mark lies at time `b` within `21 R` in position and within
`4u` in velocity of `w₀`. The velocity at time `b` is within `2 Cf τ ≤ u` of its value at `α`, so the event lies in a
fibre of `tcl_fibre'` with radius `r = 21 R` and speed `U = 4u` on a window of length `ℓ = r/U` containing `b`.
`stg_fubini_two` integrates out the pivot: `N² · mass ≤ C N² R³ u³`.
-/

@[expose] public section

namespace ChaosF.Proofs

open Set MeasureTheory Classical S6 S7
open scoped ENNReal

/-- Fubini for two labels with a fixed slice bound. -/
theorem stg_fubini_two {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (E : Set (Fin 2 → Ω)) (D : ℝ≥0∞) (hE : MeasurableSet E)
    (h₁ : ∀ x : Ω, μ {y | (MeasurableEquiv.piFinTwo fun _ : Fin 2 => Ω).symm (x, y) ∈ E} ≤ D) :
    (Measure.pi fun _ : Fin 2 => μ) E ≤ D := by
  let e := MeasurableEquiv.piFinTwo (fun _ : Fin 2 => Ω)
  have hm := measurePreserving_piFinTwo (fun _ : Fin 2 => μ)
  have hS : MeasurableSet (e.symm ⁻¹' E) := hE.preimage e.symm.measurable
  have hEq : E = e ⁻¹' (e.symm ⁻¹' E) := by
    ext w
    simp
  rw [hEq, hm.measure_preimage hS.nullMeasurableSet, Measure.prod_apply hS]
  calc _ ≤ ∫⁻ _x, D ∂μ := lintegral_mono fun x => h₁ x
    _ = D := by simp

/-- Power identity for the scales. -/
theorem stg_pow_mul (i j : ℤ) (N : ℕ) (hN : 1 ≤ N) :
    powScale i N * powScale j N = powScale (i + j) N := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  unfold powScale
  rw [← Real.rpow_add hN0]
  congr 1
  push_cast
  ring

/-- **Fixed-time mass** (point B0 (3)): one mark fixed, the other within `21 R` and `4 u`. -/
theorem stg_fix_mass (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (s b σ u : ℝ), N₀ ≤ N →
      F.Setup s P Bs T pad Cf cf N → F.α ≤ b → b ≤ F.θ → 0 ≤ σ → scBf N / 4 ≤ u →
      4 * σ * u ≤ scRf N →
      (N : ℝ≥0∞) ^ (0 + 2) * (Measure.pi fun _ : Fin (0 + 2) => RepulsiveChaos.markLaw F.E.f s)
        (stg_fix_coarse N F s b σ u (n := 0) (fun _ => True)) ≤
        ENNReal.ofReal (C * (N : ℝ) ^ 2 * scRf N ^ 3 * u ^ 3) := by
  obtain ⟨Cq, hCq, Nf, hf⟩ := tcl_fibre' P hP Bs T pad Cf cf
  obtain ⟨Nw, hpad⟩ := arr_probe_window P Bs T pad Cf cf
  obtain ⟨Ns, hs⟩ := stg_scale_facts Cf
  obtain ⟨Nb, hb⟩ := tasm_pow_le 21 (-501919) (-190194) (by norm_num)
  refine ⟨Cq * 21 ^ 3 * 64, by positivity, Nf + Nw + Ns + Nb + 2, ?_⟩
  intro F N s b σ u hN h hαb hbθ hσ hu hσR
  have hN1 : 1 ≤ N := by omega
  have hn0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hτ : 0 < scTau N := Real.rpow_pos_of_pos hn0 _
  have hR : 0 < scRf N := Real.rpow_pos_of_pos hn0 _
  have hB : 0 < scBf N := Real.rpow_pos_of_pos hn0 _
  have hu0 : 0 < u := lt_of_lt_of_le (by linarith) hu
  have hτ_len : F.θ - F.α ≤ scTau N := h.ok.length
  have hτpad := (hpad F N s (by omega) h).1
  have hcap : 2 * Cf * scTau N ≤ scBf N / 32 := (hs N (sch1 N) (by omega) le_rfl).1
  have hb21 : 21 * scRf N ≤ scBf N * scTau N := by
    have h2 : scBf N * scTau N = powScale (-190194) N := by
      rw [show scBf N = powScale (-90000) N from rfl, show scTau N = powScale (-100194) N from rfl,
        stg_pow_mul _ _ N hN1]
      norm_num
    rw [h2]
    exact hb N (by omega)
  -- the parameters of the window
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = 21 * scRf N := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U : ℝ, U = 4 * u := ⟨_, rfl⟩
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℝ, ℓ = r / U := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; linarith
  have hU0 : 0 < U := by rw [hU]; linarith
  have hℓ0 : 0 < ℓ := by rw [hℓ]; exact div_pos hr0 hU0
  have hℓU : ℓ * U = r := by rw [hℓ]; exact div_mul_cancel₀ r hU0.ne'
  have hℓτ : ℓ ≤ scTau N := by
    have : r ≤ U * scTau N := by
      rw [hU, hr]
      linarith [mul_le_mul_of_nonneg_right hu hτ.le, hb21]
    rw [hℓ]
    exact (div_le_iff₀ hU0).2 (by linarith [this])
  obtain ⟨t1, ht1⟩ : ∃ t1 : ℝ, t1 = max F.α (b - ℓ) := ⟨_, rfl⟩
  have ht1α : F.α ≤ t1 := by rw [ht1]; exact le_max_left _ _
  have hbt1 : t1 ≤ b := by rw [ht1]; exact max_le hαb (by linarith)
  have hbt2 : b ≤ t1 + ℓ := by
    rw [ht1]
    rcases max_cases F.α (b - ℓ) with ⟨hm, hle⟩ | ⟨hm, hlt⟩ <;> rw [hm] <;> linarith
  have ht2τ : t1 + ℓ ≤ F.α + scTau N := by
    rw [ht1]
    rcases max_cases F.α (b - ℓ) with ⟨hm, hle⟩ | ⟨hm, hlt⟩ <;> rw [hm]
    · linarith
    · linarith
  -- the probability measure
  have hw : ∀ j ∈ Icc F.α (F.α + scTau N), j ∈ paddedWindow F.E.T pad := fun j hj =>
    ⟨by linarith [h.ok.start, hj.1], by linarith [h.ok.order, h.ok.stop, hj.2]⟩
  have hsP : s ∈ paddedWindow F.E.T pad := hw s ⟨h.mem.1, by linarith [h.mem.2]⟩
  haveI : IsProbabilityMeasure (RepulsiveChaos.markLaw F.E.f s) :=
    (dns_markLaw_facts h.env.data.toDensData s hsP).1
  have hmeas : MeasurableSet (stg_fix_coarse N F s b σ u (n := 0) (fun _ => True)) :=
    stg_fix_coarse_meas s P Bs T pad Cf cf h hτpad b σ u ⟨hαb, hbθ⟩ (fun _ => True)
      (by simp)
  -- the pivot slices lie in a fibre
  have hsub : ∀ x y : Phase,
      (MeasurableEquiv.piFinTwo fun _ : Fin 2 => Phase).symm (x, y) ∈
        stg_fix_coarse N F s b σ u (n := 0) (fun _ => True) →
      y ∈ {w : Phase | ∃ t ∈ Icc t1 (t1 + ℓ), ‖(F.E.φ t s x).1 - (F.E.φ t s w).1‖ ≤ r ∧
        ‖(F.E.φ t s x).2 - (F.E.φ t s w).2‖ ≤ U} := by
    intro x y hxy
    have hxy' : (True ∧ scBf N / 4 ≤ ‖(F.E.φ F.α s x - F.E.φ F.α s y).2‖ ∧
        ‖(F.E.φ F.α s x - F.E.φ F.α s y).2‖ ≤ 3 * u ∧
        ‖(F.E.φ b s x - F.E.φ b s y).1‖ ≤ 20 * scRf N + 4 * σ * u) := hxy
    obtain ⟨-, -, hv1, hp⟩ := hxy'
    have hN2 : 2 ≤ N := h.two
    let Z : Config N := fun k => if (k : ℕ) = 0 then x else y
    have hZi : Z ⟨0, by omega⟩ = x := by simp [Z]
    have hZj : Z ⟨1, by omega⟩ = y := by simp [Z]
    have hrel : ∀ t, F.rel s Z ⟨0, by omega⟩ ⟨1, by omega⟩ t = F.E.φ t s x - F.E.φ t s y := by
      intro t
      simp only [Pred.rel, Pred.path, hZi, hZj]
    have hcapZ := cap_rel_vel_bound s Z P Bs T pad Cf cf h ⟨0, by omega⟩ ⟨1, by omega⟩ b ⟨hαb, hbθ⟩
    simp only [hrel, Prod.snd_sub] at hcapZ
    rw [Prod.snd_sub] at hv1
    rw [Prod.fst_sub] at hp
    have hvb : ‖(F.E.φ b s x).2 - (F.E.φ b s y).2‖ ≤ U := by
      have h1 := norm_add_le ((F.E.φ b s x).2 - (F.E.φ b s y).2 -
        ((F.E.φ F.α s x).2 - (F.E.φ F.α s y).2)) ((F.E.φ F.α s x).2 - (F.E.φ F.α s y).2)
      rw [sub_add_cancel] at h1
      rw [hU]
      linarith
    have hpos : ‖(F.E.φ b s x).1 - (F.E.φ b s y).1‖ ≤ r := by
      rw [hr]
      linarith
    exact ⟨b, ⟨hbt1, hbt2⟩, hpos, hvb⟩
  have hfib : ∀ x : Phase, (RepulsiveChaos.markLaw F.E.f s)
      {y | (MeasurableEquiv.piFinTwo fun _ : Fin 2 => Phase).symm (x, y) ∈
        stg_fix_coarse N F s b σ u (n := 0) (fun _ => True)} ≤
      ENNReal.ofReal (Cq * (t1 + ℓ - t1) * r ^ 2 * (U * min 1 (U ^ 3))) := by
    intro x
    refine (measure_mono fun y hy => hsub x y hy).trans ?_
    exact hf F N s t1 (t1 + ℓ) r U x (by omega) h ht1α (le_add_of_nonneg_right hℓ0.le) ht2τ hr0 hU0
      (le_of_eq (by rw [show t1 + ℓ - t1 = ℓ by ring, hℓU]))
  have hreal : Cq * (t1 + ℓ - t1) * r ^ 2 * (U * min 1 (U ^ 3)) ≤ Cq * 21 ^ 3 * 64 * scRf N ^ 3 * u ^ 3 := by
    have e1 : Cq * (t1 + ℓ - t1) * r ^ 2 * (U * min 1 (U ^ 3)) = Cq * r ^ 3 * min 1 (U ^ 3) := by
      rw [show t1 + ℓ - t1 = ℓ by ring]
      rw [show Cq * ℓ * r ^ 2 * (U * min 1 (U ^ 3)) = Cq * r ^ 2 * (ℓ * U) * min 1 (U ^ 3) by ring, hℓU]
      ring
    have hm : min 1 (U ^ 3) ≤ U ^ 3 := min_le_right _ _
    have hC0 : 0 ≤ Cq * r ^ 3 := by positivity
    calc _ = Cq * r ^ 3 * min 1 (U ^ 3) := e1
      _ ≤ Cq * r ^ 3 * U ^ 3 := mul_le_mul_of_nonneg_left hm hC0
      _ = Cq * 21 ^ 3 * 64 * scRf N ^ 3 * u ^ 3 := by rw [hr, hU]; ring
  have hNN : (N : ℝ≥0∞) ^ (0 + 2) = ENNReal.ofReal ((N : ℝ) ^ 2) := by
    rw [zero_add, ENNReal.ofReal_pow hn0.le, ENNReal.ofReal_natCast]
  have hX := stg_fubini_two (RepulsiveChaos.markLaw F.E.f s) (stg_fix_coarse N F s b σ u (n := 0) (fun _ => True))
    (ENNReal.ofReal (Cq * (t1 + ℓ - t1) * r ^ 2 * (U * min 1 (U ^ 3)))) hmeas hfib
  calc (N : ℝ≥0∞) ^ (0 + 2) * (Measure.pi fun _ : Fin (0 + 2) => RepulsiveChaos.markLaw F.E.f s)
        (stg_fix_coarse N F s b σ u (n := 0) (fun _ => True))
      ≤ ENNReal.ofReal ((N : ℝ) ^ 2) * ENNReal.ofReal (Cq * 21 ^ 3 * 64 * scRf N ^ 3 * u ^ 3) := by
        rw [hNN]
        exact mul_le_mul_of_nonneg_left (hX.trans (ENNReal.ofReal_le_ofReal hreal)) zero_le
    _ = ENNReal.ofReal ((N : ℝ) ^ 2 * (Cq * 21 ^ 3 * 64 * scRf N ^ 3 * u ^ 3)) :=
        (ENNReal.ofReal_mul (sq_nonneg _)).symm
    _ ≤ ENNReal.ofReal (Cq * 21 ^ 3 * 64 * (N : ℝ) ^ 2 * scRf N ^ 3 * u ^ 3) :=
        ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

end ChaosF.Proofs
