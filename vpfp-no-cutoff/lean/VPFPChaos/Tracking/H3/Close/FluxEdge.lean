module

public import VPFPChaos.Tracking.H3.Close.H3Residuals
public import VPFPChaos.Tracking.H3.Close.H3ClosingAux

/-!
# FluxRepInput boundary cases `k = n` and `k = 0`

This module settles the two boundary cases of the H3 flux representation:

* when `k = n` there is no tail label `j ≥ k`, so the exterior flux
  `trkH3_m6_fluxExt` vanishes pointwise and the total flux equals its `c`-part;
  consequently the full `FluxRepInput` conclusion at `k = n` follows from the
  `c`-part density/pairing data alone (with `Jext = 0`);
* when `k = 0` all `Fin k` families are empty, and the conclusion holds
  vacuously with `Jc = Jext = 0`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H3Close

open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal
open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.H3
open VPFPChaos.Tracking.M6

/-- When `k = n`, the exterior flux `trkH3_m6_fluxExt` vanishes pointwise. -/
lemma trkH3Edge_fluxExt_eq_zero
    {φ : Pos → ℝ} {N n k : ℕ} {Z : Config n × Noise n → ℝ → Config n}
    {s : ℝ} (hk : k ≤ n) (hkn : k = n) (ω : Config n × Noise n) (i : Fin k) :
    trkH3_m6_fluxExt φ N k Z s hk ω i = 0 := by
  unfold trkH3_m6_fluxExt
  have hsum : (∑ j : Fin n, if k ≤ (j : ℕ) then
      trkH3_A φ (trkH3_a N) ((Z ω s (Fin.castLE hk i)).1 - (Z ω s j).1) else 0) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    have hj : ¬ k ≤ (j : ℕ) := by omega
    simp [hj]
  rw [hsum]
  simp

/-- When `k = n`, the total H3 flux vector is its `c`-part. -/
lemma trkH3Edge_fluxVec_eq_fluxC
    {φ : Pos → ℝ} {N n k : ℕ} {E : ℝ → Pos → Pos}
    {Z : Config n × Noise n → ℝ → Config n} {s : ℝ}
    (hk : k ≤ n) (hkn : k = n) (ω : Config n × Noise n) (i : Fin k) :
    trkH3_m6_fluxVec φ N E k Z s hk ω i =
      trkH3_m6_fluxC φ N E k Z s hk ω i := by
  unfold trkH3_m6_fluxVec
  rw [trkH3Edge_fluxExt_eq_zero hk hkn ω i, add_zero]

/-- When `k = n`, `trkH3_fluxPair` is the pairing of the `c`-part alone. -/
lemma trkH3Edge_fluxPair_eq_c
    {φ : Pos → ℝ} {m : ℝ} {N n k : ℕ} {b M0 T : ℝ}
    {E : ℝ → Pos → Pos} {Z : Config n × Noise n → ℝ → Config n}
    {t s : ℝ} {α : ℝ} {u : ℝ → Phase → ℝ} {Gfun : ℝ → Phase → Pos}
    {mfun : ℝ → ℝ} {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)}
    (hk : k ≤ n) (hkn : k = n)
    (ψ : (Fin k → Phase) → ℝ) :
    trkH3_fluxPair φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s ψ =
      ∫ ω, trkH3_weight φ m N b M0 T E k hk α u Gfun mfun Z t s ω *
        (∑ i : Fin k, inner ℝ
          (trkH3_m6_fluxC φ N E k Z s hk ω i)
          (gradient (fun v : Pos => ψ (Function.update
            (fun l : Fin k => Z ω s (Fin.castLE hk l)) i
            (((fun l : Fin k => Z ω s (Fin.castLE hk l)) i).1, v)))
            (((fun l : Fin k => Z ω s (Fin.castLE hk l)) i).2)))
        ∂(sampleLaw n fIn W) := by
  unfold trkH3_fluxPair
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  have hsum0 : ∀ i : Fin k,
      (∑ j : Fin n, if k ≤ (j : ℕ) then
        trkH3_A φ (trkH3_a N) ((Z ω s (Fin.castLE hk i)).1 - (Z ω s j).1) else 0) = 0 := by
    intro i
    refine Finset.sum_eq_zero fun j _ => ?_
    have hj : ¬ k ≤ (j : ℕ) := by omega
    simp [hj]
  have hsum : (∑ i : Fin k, inner ℝ
      (trkH3_c φ (trkH3_a N) N E (Z ω) s (Fin.castLE hk i) +
        (N : ℝ)⁻¹ • ∑ j : Fin n, if k ≤ (j : ℕ) then
          trkH3_A φ (trkH3_a N)
            ((Z ω s (Fin.castLE hk i)).1 - (Z ω s j).1) else 0)
      (gradient (fun v : Pos => ψ (Function.update
        (fun l : Fin k => Z ω s (Fin.castLE hk l)) i
        (((fun l : Fin k => Z ω s (Fin.castLE hk l)) i).1, v)))
        (((fun l : Fin k => Z ω s (Fin.castLE hk l)) i).2))) =
      ∑ i : Fin k, inner ℝ
        (trkH3_m6_fluxC φ N E k Z s hk ω i)
        (gradient (fun v : Pos => ψ (Function.update
          (fun l : Fin k => Z ω s (Fin.castLE hk l)) i
          (((fun l : Fin k => Z ω s (Fin.castLE hk l)) i).1, v)))
          (((fun l : Fin k => Z ω s (Fin.castLE hk l)) i).2)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have hraw : trkH3_c φ (trkH3_a N) N E (Z ω) s (Fin.castLE hk i) +
        (N : ℝ)⁻¹ • (∑ j : Fin n, if k ≤ (j : ℕ) then
          trkH3_A φ (trkH3_a N)
            ((Z ω s (Fin.castLE hk i)).1 - (Z ω s j).1) else (0 : Pos)) =
        trkH3_c φ (trkH3_a N) N E (Z ω) s (Fin.castLE hk i) := by
      rw [hsum0 i, smul_zero, add_zero]
    rw [hraw]
    rfl
  dsimp only
  rw [hsum]

/-- **`FluxRepInput` at `k = n`.**  Given the `c`-part density/flux pairing
(and the exact pointwise bound and measurability), the FluxRepInput conclusion
at `k = n` holds with `Jext = 0`. -/
theorem trkH3Edge_fluxRepInput_k_n
    {φ : Pos → ℝ} {m : ℝ} {N n k : ℕ} {b M0 T : ℝ}
    {E : ℝ → Pos → Pos} {Z : Config n × Noise n → ℝ → Config n}
    {t s : ℝ} {α : ℝ} {u : ℝ → Phase → ℝ} {Gfun : ℝ → Phase → Pos}
    {mfun : ℝ → ℝ} {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)}
    (hk : k ≤ n) (hkn : k = n)
    (hα : α = 0 ∨ α = (trkH3_a N) ^ 2 ∨ α = -((trkH3_a N) ^ 2))
    (hcPart : ∃ Jc : Fin k → (Fin k → Phase) → Pos,
      (∀ i, Measurable (Jc i)) ∧
      (∀ᵐ z ∂(volume : Measure (Fin k → Phase)), ∀ i,
        ‖Jc i z‖ ≤ trkH3_B b N *
          trkH3_hdens φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s z) ∧
      (∀ Y : Fin k → (Fin k → Phase) → Pos,
        (∀ i, Measurable (Y i)) →
        (∃ CY : ℝ, 0 ≤ CY ∧ ∀ i z, ‖Y i z‖ ≤ CY) →
        (∫ z, ∑ i : Fin k, inner ℝ (Jc i z) (Y i z)
            ∂(volume : Measure (Fin k → Phase))) =
          ∫ ω, trkH3_weight φ m N b M0 T E k hk α u Gfun mfun Z t s ω *
            (∑ i : Fin k, inner ℝ
              (trkH3_m6_fluxC φ N E k Z s hk ω i)
              (Y i (trkH3_m6_proj n k hk Z s ω)))
            ∂(sampleLaw n fIn W))) :
    ∃ (Jc Jext : Fin k → (Fin k → Phase) → Pos),
      (∀ i, Measurable (Jc i)) ∧
      (∀ i, Measurable (Jext i)) ∧
      (∀ᵐ z ∂(volume : Measure (Fin k → Phase)), ∀ i,
        ‖Jc i z‖ ≤ trkH3_B b N *
          trkH3_hdens φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s z) ∧
      (∀ i, ∀ (_hk1 : k + 1 ≤ n),
        Jext i =ᵐ[volume]
          trkH3_m6_extProfile φ m N b M0 T E k _hk1 α u Gfun mfun
            fIn W Z t s i) ∧
      (∀ i, k = n → Jext i =ᵐ[volume] (fun _ => (0 : Pos))) ∧
      (∀ ψ : (Fin k → Phase) → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
        (∫ z, ∑ i : Fin k, inner ℝ (Jc i z + Jext i z)
            (gradient (fun v : Pos => ψ (Function.update z i ((z i).1, v))) (z i).2)
            ∂(volume : Measure (Fin k → Phase))) =
          trkH3_fluxPair φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s ψ) := by
  obtain ⟨Jc, hJc_meas, hJc_bound, hJc_pair⟩ := hcPart
  refine ⟨Jc, fun _ _ => 0, hJc_meas, fun _ => measurable_const, hJc_bound, ?_, ?_, ?_⟩
  · intro i hk1
    omega
  · intro i _
    exact Filter.Eventually.of_forall fun _ => rfl
  · intro ψ hψ hcs
    let Y : Fin k → (Fin k → Phase) → Pos := fun i z =>
      gradient (fun v : Pos => ψ (Function.update z i ((z i).1, v))) (z i).2
    have hY_meas : ∀ i, Measurable (Y i) := fun i =>
      trkH3_m6_slice_grad_measurable hψ i
    obtain ⟨CY, hCY0, hCY⟩ := trkH3_m6_slice_grad_bound hψ hcs
    have hbound : (∫ z, ∑ i : Fin k, inner ℝ (Jc i z + (fun _ _ => (0 : Pos)) i z)
          (Y i z) ∂(volume : Measure (Fin k → Phase))) =
        ∫ z, ∑ i : Fin k, inner ℝ (Jc i z) (Y i z)
          ∂(volume : Measure (Fin k → Phase)) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
      refine Finset.sum_congr rfl fun i _ => ?_
      simp
    rw [hbound, hJc_pair Y hY_meas ⟨CY, hCY0, hCY⟩,
      trkH3Edge_fluxPair_eq_c (φ := φ) (m := m) (N := N) (n := n) (k := k)
        (b := b) (M0 := M0) (T := T) (E := E) (Z := Z) (t := t) (s := s)
        (α := α) (u := u) (Gfun := Gfun) (mfun := mfun) (fIn := fIn) (W := W)
        hk hkn ψ]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    congr 1

/-- **`FluxRepInput` at `k = 0`.**  All `Fin 0` families are empty, so the
conclusion is vacuous with `Jc = Jext = 0`. -/
theorem trkH3Edge_fluxRepInput_k_zero
    {φ : Pos → ℝ} {m : ℝ} {N n k : ℕ} {b M0 T : ℝ}
    {E : ℝ → Pos → Pos} {Z : Config n × Noise n → ℝ → Config n}
    {t s : ℝ} {α : ℝ} {u : ℝ → Phase → ℝ} {Gfun : ℝ → Phase → Pos}
    {mfun : ℝ → ℝ} {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)}
    (hk : k ≤ n) (hk0 : k = 0)
    (hα : α = 0 ∨ α = (trkH3_a N) ^ 2 ∨ α = -((trkH3_a N) ^ 2)) :
    ∃ (Jc Jext : Fin k → (Fin k → Phase) → Pos),
      (∀ i, Measurable (Jc i)) ∧
      (∀ i, Measurable (Jext i)) ∧
      (∀ᵐ z ∂(volume : Measure (Fin k → Phase)), ∀ i,
        ‖Jc i z‖ ≤ trkH3_B b N *
          trkH3_hdens φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s z) ∧
      (∀ i, ∀ (_hk1 : k + 1 ≤ n),
        Jext i =ᵐ[volume]
          trkH3_m6_extProfile φ m N b M0 T E k _hk1 α u Gfun mfun
            fIn W Z t s i) ∧
      (∀ i, k = n → Jext i =ᵐ[volume] (fun _ => (0 : Pos))) ∧
      (∀ ψ : (Fin k → Phase) → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
        (∫ z, ∑ i : Fin k, inner ℝ (Jc i z + Jext i z)
            (gradient (fun v : Pos => ψ (Function.update z i ((z i).1, v))) (z i).2)
            ∂(volume : Measure (Fin k → Phase))) =
          trkH3_fluxPair φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s ψ) := by
  subst k
  let Z0 : Fin 0 → (Fin 0 → Phase) → Pos := fun i => Fin.elim0 i
  refine ⟨Z0, Z0, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact Fin.elim0 i
  · intro i
    exact Fin.elim0 i
  · exact Filter.Eventually.of_forall fun _z i => Fin.elim0 i
  · intro i
    exact Fin.elim0 i
  · intro i
    exact Fin.elim0 i
  · intro ψ _hψ _hcs
    have hL : (∫ z : Fin 0 → Phase,
        ∑ i : Fin 0, inner ℝ (Z0 i z + Z0 i z)
          (gradient (fun v : Pos => ψ (Function.update z i ((z i).1, v))) (z i).2)
          ∂(volume : Measure (Fin 0 → Phase))) = 0 := by
      simp [Z0]
    have hR : trkH3_fluxPair φ m N b M0 T E 0 hk α u Gfun mfun fIn W Z t s ψ = 0 := by
      unfold trkH3_fluxPair
      simp
    rw [hL, hR]

/-- **`FluxRepInput` at `k = n`, weighted-measure pairing form.**  Variant of
`trkH3Edge_fluxRepInput_k_n` whose `c`-part pairing is stated against the
weighted measure `trkH3_m6_μw` (the form produced by the vector
Radon--Nikodym construction); an a.e. measurability hypothesis on the
`ofReal` weight converts it to the `trkH3_fluxPair` integral. -/
theorem trkH3Edge_fluxRepInput_k_n_of_muW
    {φ : Pos → ℝ} {m : ℝ} {N n k : ℕ} {b M0 T : ℝ}
    {E : ℝ → Pos → Pos} {Z : Config n × Noise n → ℝ → Config n}
    {t s : ℝ} {α : ℝ} {u : ℝ → Phase → ℝ} {Gfun : ℝ → Phase → Pos}
    {mfun : ℝ → ℝ} {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)}
    (hk : k ≤ n) (hkn : k = n)
    (hα : α = 0 ∨ α = (trkH3_a N) ^ 2 ∨ α = -((trkH3_a N) ^ 2))
    (hwt_ae : AEMeasurable (fun ω : Config n × Noise n =>
      ENNReal.ofReal (trkH3_weight φ m N b M0 T E k hk α u Gfun mfun Z t s ω))
      (sampleLaw n fIn W))
    (hcPart : ∃ Jc : Fin k → (Fin k → Phase) → Pos,
      (∀ i, Measurable (Jc i)) ∧
      (∀ᵐ z ∂(volume : Measure (Fin k → Phase)), ∀ i,
        ‖Jc i z‖ ≤ trkH3_B b N *
          trkH3_hdens φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s z) ∧
      (∀ Y : Fin k → (Fin k → Phase) → Pos,
        (∀ i, Measurable (Y i)) →
        (∃ CY : ℝ, 0 ≤ CY ∧ ∀ i z, ‖Y i z‖ ≤ CY) →
        (∫ z, ∑ i : Fin k, inner ℝ (Jc i z) (Y i z)
            ∂(volume : Measure (Fin k → Phase))) =
          ∫ ω, ∑ i : Fin k, inner ℝ
              (trkH3_m6_fluxC φ N E k Z s hk ω i)
              (Y i (trkH3_m6_proj n k hk Z s ω))
            ∂(trkH3_m6_μw φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s))) :
    ∃ (Jc Jext : Fin k → (Fin k → Phase) → Pos),
      (∀ i, Measurable (Jc i)) ∧
      (∀ i, Measurable (Jext i)) ∧
      (∀ᵐ z ∂(volume : Measure (Fin k → Phase)), ∀ i,
        ‖Jc i z‖ ≤ trkH3_B b N *
          trkH3_hdens φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s z) ∧
      (∀ i, ∀ (_hk1 : k + 1 ≤ n),
        Jext i =ᵐ[volume]
          trkH3_m6_extProfile φ m N b M0 T E k _hk1 α u Gfun mfun
            fIn W Z t s i) ∧
      (∀ i, k = n → Jext i =ᵐ[volume] (fun _ => (0 : Pos))) ∧
      (∀ ψ : (Fin k → Phase) → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
        (∫ z, ∑ i : Fin k, inner ℝ (Jc i z + Jext i z)
            (gradient (fun v : Pos => ψ (Function.update z i ((z i).1, v))) (z i).2)
            ∂(volume : Measure (Fin k → Phase))) =
          trkH3_fluxPair φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s ψ) := by
  obtain ⟨Jc, hmeas, hbound, hpairμ⟩ := hcPart
  let P : Measure (Config n × Noise n) := sampleLaw n fIn W
  let μw : Measure (Config n × Noise n) :=
    trkH3_m6_μw φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s
  let wt : Config n × Noise n → ℝ := fun ω =>
    trkH3_weight φ m N b M0 T E k hk α u Gfun mfun Z t s ω
  have hwt_nn : ∀ ω, 0 ≤ wt ω := fun ω =>
    trkH3_m6_weight_nonneg φ m N b M0 T E k hk α u Gfun mfun Z t s ω
  have hconv : ∀ g : Config n × Noise n → ℝ,
      (∫ ω, g ω ∂μw) = ∫ ω, wt ω * g ω ∂P := by
    intro g
    dsimp only [μw, P, wt]
    unfold trkH3_m6_μw
    rw [integral_withDensity_eq_integral_toReal_smul₀ hwt_ae
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) g]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    change (ENNReal.ofReal (trkH3_weight φ m N b M0 T E k hk α u Gfun mfun Z t s ω)).toReal •
        g ω = trkH3_weight φ m N b M0 T E k hk α u Gfun mfun Z t s ω * g ω
    rw [ENNReal.toReal_ofReal (hwt_nn ω), smul_eq_mul]
  have hpairP : ∀ Y : Fin k → (Fin k → Phase) → Pos,
      (∀ i, Measurable (Y i)) →
      (∃ CY : ℝ, 0 ≤ CY ∧ ∀ i z, ‖Y i z‖ ≤ CY) →
      (∫ z, ∑ i : Fin k, inner ℝ (Jc i z) (Y i z)
          ∂(volume : Measure (Fin k → Phase))) =
        ∫ ω, trkH3_weight φ m N b M0 T E k hk α u Gfun mfun Z t s ω *
          (∑ i : Fin k, inner ℝ
            (trkH3_m6_fluxC φ N E k Z s hk ω i)
            (Y i (trkH3_m6_proj n k hk Z s ω)))
          ∂(sampleLaw n fIn W) := by
    intro Y hYm hYb
    rw [hpairμ Y hYm hYb]
    exact hconv (fun ω => ∑ i : Fin k, inner ℝ
      (trkH3_m6_fluxC φ N E k Z s hk ω i)
      (Y i (trkH3_m6_proj n k hk Z s ω)))
  exact trkH3Edge_fluxRepInput_k_n hk hkn hα ⟨Jc, hmeas, hbound, hpairP⟩

end VPFPChaos.Tracking.H3Close
