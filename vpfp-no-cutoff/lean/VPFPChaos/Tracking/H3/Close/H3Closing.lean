module

public import VPFPChaos.Tracking.H3.Close.H3Residuals
public import VPFPChaos.Tracking.H3.Close.H3ClosingAux
public import VPFPChaos.Tracking.H3.Close.H3ClosingInit
public import VPFPChaos.Tracking.H3.FluxClause
public import VPFPChaos.Tracking.Support.SupportY

/-!
# Block H3 closing theorem

Assembles `Interface.trkH3All` from the four residual analytic inputs of
`H3Residuals`: uniform centred moments, finiteness of the weighted moments,
the canonical flux decomposition, and the dual estimate for the exterior Newton kernel.
The initial rate `lam0` is fixed before the closing constant; that constant is then
chosen before `b`, `L0`, `N`, `ν`, `C₀'` and the data.  In particular the initial
constants are uniform in `C₀'`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H3Close

open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal
open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.H3
open VPFPChaos.Tracking.Support

/-- **Block H3** from the four isolated residual inputs. -/
theorem trkH3Close_all_of_residuals (hRes : trkH3Close_Residuals) :
    Interface.trkH3All := by
  obtain ⟨hMom, hFin, hFluxRep, hExt⟩ := hRes
  intro T C0 m κ hT hm hκ φ hφ M0 hM0 lam0 hlam0pos hlam0lt
  obtain ⟨C1, hC1pos, hC1ge1, hP1⟩ :=
    trkH3Close_part_init hMom hFin T C0 m κ hT hm hκ φ hφ M0 hM0 lam0 hlam0pos hlam0lt
  obtain ⟨Cext, hCextpos, hExtB⟩ :=
    hExt T C0 m κ hT hm hκ φ hφ M0 hM0 lam0 hlam0pos hlam0lt
  let C : ℝ := max C1 (Cext + 1)
  have hC1le : C1 ≤ C := le_max_left _ _
  have hCextle : Cext ≤ C := by
    have h1 : Cext ≤ Cext + 1 := by linarith
    exact le_trans h1 (le_max_right _ _)
  have hCge1 : 1 ≤ C := le_trans hC1ge1 hC1le
  have hCpos : 0 < C := lt_of_lt_of_le hC1pos hC1le
  refine ⟨C, hCpos, fun b hb => ?_⟩
  obtain ⟨L01, hL01, hP1b⟩ := hP1 b hb
  obtain ⟨L0f, hL0f, hFinb⟩ :=
    (hFin T C0 m κ hT hm hκ φ hφ M0 hM0 lam0 hlam0pos hlam0lt) b hb
  obtain ⟨L0r, hL0r, hRepb⟩ :=
    (hFluxRep T C0 m κ hT hm hκ φ hφ M0 hM0 lam0 hlam0pos hlam0lt) b hb
  obtain ⟨L0d, hL0d, hExtb⟩ := hExtB b hb
  let L0 : ℝ := max (max L01 L0f) (max L0r L0d)
  have hL01le : L01 ≤ L0 := le_trans (le_max_left _ _) (le_max_left _ _)
  have hL0fle : L0f ≤ L0 := le_trans (le_max_right _ _) (le_max_left _ _)
  have hL0rle : L0r ≤ L0 := le_trans (le_max_left _ _) (le_max_right _ _)
  have hL0dle : L0d ≤ L0 := le_trans (le_max_right _ _) (le_max_right _ _)
  have hL0gt : 2 * b + 1 < L0 := by
    have h := hL01
    have hle := hL01le
    linarith
  refine ⟨L0, hL0gt, ?_⟩
  intro N ν hN hrange fIn W E γ C₀' hC₀' hD n hnlo hnhi Z hZ q hqeq
    lam hlam hlam0eq t ht u Gfun hB y0 jc0 mfun hu hmf k hk α hα
  have hlam0 : lam 0 < min (κ / 2) (1 / 2) := by rwa [hlam0eq]
  have hr1 : InRange L01 ν N := trkH3Close_inRange_mono hL01le hrange
  have hrf : InRange L0f ν N := trkH3Close_inRange_mono hL0fle hrange
  have hrr : InRange L0r ν N := trkH3Close_inRange_mono hL0rle hrange
  have hre : InRange L0d ν N := trkH3Close_inRange_mono hL0dle hrange
  have ha_pos : 0 < trkH3_a N := trkH3_a_pos hN
  have hNnonneg : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  obtain ⟨hinit1, hproj1, hAn1⟩ := hP1b N ν hN hr1 fIn W E γ C₀' hC₀' hD
    n hnlo hnhi Z hZ q hqeq lam hlam hlam0eq t ht u Gfun hB y0 jc0 mfun hu hmf k hk α hα
  -- initial bound upgraded to `C`
  have hinitC : trkH3_Y φ m N b M0 T E k hk q α u Gfun mfun fIn W Z lam t 0 ≤
      C ^ k * Real.exp (C * (N : ℝ) * α ^ 2 / trkH3_a N) :=
    hinit1.trans (trkH3Close_init_rhs_mono hC1pos hC1le hNnonneg ha_pos)
  -- projection upgraded to `C`
  have hprojC : ∀ s ∈ Icc (0 : ℝ) t, ∀ (j : ℕ), (j = 1 ∨ j = 2) →
      ∀ (hkj : k + j ≤ n) (Φ : (Fin k → Phase) → (Fin j → Phase) → ℝ),
        trkH3_projection φ m N b M0 T E k hk q α u Gfun mfun fIn W Z lam t s C j hkj Φ := by
    intro s hs j hj hkj Φ hΦ hΦm
    have hbase := hproj1 s hs j hj hkj Φ hΦ hΦm
    refine hbase.trans ?_
    have hYnn : 0 ≤ trkH3_Y φ m N b M0 T E (k + j) hkj q α u Gfun mfun
        fIn W Z lam t s :=
      trkSupport_trkH3_Y_nonneg φ m N b M0 T E (k + j) hkj q α u Gfun mfun
        fIn W Z lam t s
    have hmul : C1 * trkH3_Y φ m N b M0 T E (k + j) hkj q α u Gfun mfun
          fIn W Z lam t s ≤
        C * trkH3_Y φ m N b M0 T E (k + j) hkj q α u Gfun mfun
          fIn W Z lam t s :=
      mul_le_mul_of_nonneg_right hC1le hYnn
    exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hmul) bot_le
  -- `A`-norm upgraded to `C`
  have hAnC : trkH3_A_norm φ N q ≤
        ENNReal.ofReal (C * (trkH3_a N) ^ (1 - 3 / (q : ℝ))) ∧
      (trkH3_a N) ^ (1 - 3 / (q : ℝ)) ≤ C * trkH3_a N := by
    refine ⟨hAn1.1.trans ?_, hAn1.2.trans ?_⟩
    · refine ENNReal.ofReal_le_ofReal ?_
      exact mul_le_mul_of_nonneg_right hC1le (Real.rpow_nonneg ha_pos.le _)
    · exact mul_le_mul_of_nonneg_right hC1le ha_pos.le
  -- flux conjunct
  have hq2 : 2 ≤ q := by
    have hqN : q = trkH3_q N := hqeq
    have hN2 : 2 ≤ N := hN
    rw [hqN]
    unfold trkH3_q trkH3_L
    have hlog : (1 : ℝ) < Real.log (Real.exp 1 + (N : ℝ)) := by
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      have hlt : Real.exp 1 < Real.exp 1 + (N : ℝ) := by linarith
      have h := Real.log_lt_log (Real.exp_pos 1) hlt
      rwa [Real.log_exp] at h
    have hle : Real.log (Real.exp 1 + (N : ℝ)) ≤
        (Nat.ceil (Real.log (Real.exp 1 + (N : ℝ))) : ℝ) := Nat.le_ceil _
    have h1 : (1 : ℝ) < (Nat.ceil (Real.log (Real.exp 1 + (N : ℝ))) : ℝ) :=
      lt_of_lt_of_le hlog hle
    have h2 : 1 < Nat.ceil (Real.log (Real.exp 1 + (N : ℝ))) := by exact_mod_cast h1
    omega
  have hB_nn : 0 ≤ trkH3_B b N := mul_nonneg ha_pos.le (Real.exp_pos _).le
  have hex : ∀ s ∈ Icc (0 : ℝ) t,
      ∃ (Jc Jext : Fin k → (Fin k → Phase) → Pos),
        (∀ i, Measurable (Jc i)) ∧ (∀ i, Measurable (Jext i)) ∧
        (∀ᵐ z ∂(volume : Measure (Fin k → Phase)), ∀ i,
          ‖Jc i z‖ ≤ trkH3_B b N *
            trkH3_hdens φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s z) ∧
        (∀ i, ∀ (hk1 : k + 1 ≤ n),
          Jext i =ᵐ[volume] trkH3_m6_extProfile φ m N b M0 T E k hk1 α u Gfun
            mfun fIn W Z t s i) ∧
        (∀ i, k = n → Jext i =ᵐ[volume] (fun _ => (0 : Pos))) ∧
        (∀ ψ : (Fin k → Phase) → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
          (∫ z, ∑ i : Fin k, inner ℝ (Jc i z + Jext i z)
              (gradient (fun v : Pos => ψ (Function.update z i ((z i).1, v))) (z i).2)
              ∂(volume : Measure (Fin k → Phase))) =
            trkH3_fluxPair φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s ψ) := by
    intro s hs
    exact hRepb N ν hN hrr fIn W E γ C₀' hC₀' hD n hnlo hnhi Z hZ q hqeq
      lam hlam hlam0eq t ht u Gfun hB y0 jc0 mfun hu hmf s hs k hk α hα
  classical
  let J : ℝ → Fin k → (Fin k → Phase) → Pos := fun s i z =>
    if hs : s ∈ Icc (0 : ℝ) t then
      (Classical.choose (hex s hs)) i z +
        (Classical.choose (Classical.choose_spec (hex s hs))) i z
    else 0
  refine ⟨hinitC, hprojC, ⟨J, ?_, ?_⟩, hAnC⟩
  · -- `trkH3_Jrepr`
    intro s hs ψ hψ hcs
    have hGood := Classical.choose_spec (Classical.choose_spec (hex s hs))
    have hpair := hGood.2.2.2.2.2 ψ hψ hcs
    simp only [J, dif_pos hs]
    exact hpair
  · -- flux norm bound
    intro s hs i
    by_cases hk0 : k = 0
    · subst k
      exact Fin.elim0 i
    have hGood := Classical.choose_spec (Classical.choose_spec (hex s hs))
    obtain ⟨hJc_meas, hJext_meas, hJc_bound, hJext_eqext, hJext_zero, _hpair⟩ := hGood
    let Jc := Classical.choose (hex s hs)
    let Jext := Classical.choose (Classical.choose_spec (hex s hs))
    have hYfin : (∫⁻ z : Fin k → Phase,
        ENNReal.ofReal ((Real.exp (lam s * trkH3_Hk φ N k z) *
          trkH3_hdens φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s z) ^ q *
          trkH3_Wcal m q k z) ∂(volume : Measure (Fin k → Phase))) ≠ ⊤ :=
      hFinb N ν hN hrf fIn W E γ C₀' hC₀' hD n hnlo hnhi Z hZ q hqeq
        lam hlam hlam0eq t ht u Gfun hB y0 jc0 mfun hu hmf s hs k hk α hα
    have hJdefi : (fun z => J s i z) = fun z => Jc i z + Jext i z := by
      funext z
      simp only [J, Jc, Jext, dif_pos hs]
    rw [hJdefi]
    by_cases hk1 : k + 1 ≤ n
    · -- exterior part present: use the uniform exterior profile bound and the exact triangle inequality
      have hIntJc : Integrable (fun z : Fin k → Phase =>
          (Real.exp (lam s * trkH3_Hk φ N k z) * ‖Jc i z‖) ^ q *
            trkH3_Wcal m q k z) (volume : Measure (Fin k → Phase)) := by
        have hJc_bound_i : ∀ᵐ z ∂(volume : Measure (Fin k → Phase)),
            ‖Jc i z‖ ≤ trkH3_B b N *
              trkH3_hdens φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s z := by
          filter_upwards [hJc_bound] with z hz
          exact hz i
        exact trkH3_m6_c_integrand_integrable (φ := φ) hφ (m := m) (N := N)
          (by omega : 1 ≤ N) (b := b) (M0 := M0) (T := T) (E := E) (n := n)
          (k := k) hk (α := α) (u := u) (Gfun := Gfun) (mfun := mfun)
          (fIn := fIn) (W := W) (Z := Z) (t := t) (s := s) (q := q) hq2
          lam (J := fun z => Jc i z) (hJc_meas i) hJc_bound_i hYfin
      have hJext_eq_i : Jext i =ᵐ[volume]
          trkH3_m6_extProfile φ m N b M0 T E k hk1 α u Gfun mfun fIn W Z t s i :=
        hJext_eqext i hk1
      obtain ⟨hIntExtProfile, hExtBound⟩ :=
        hExtb N ν hN hre fIn W E γ C₀' hC₀' hD n hnlo hnhi Z hZ q hqeq
          lam hlam hlam0eq t ht u Gfun hB y0 jc0 mfun hu hmf s hs k hk α hα hk1 i
      have hIntJext : Integrable (fun z : Fin k → Phase =>
          (Real.exp (lam s * trkH3_Hk φ N k z) * ‖Jext i z‖) ^ q *
            trkH3_Wcal m q k z) (volume : Measure (Fin k → Phase)) := by
        refine hIntExtProfile.congr ?_
        filter_upwards [hJext_eq_i] with z hz
        rw [hz]
      have hIntSum : Integrable (fun z : Fin k → Phase =>
          (Real.exp (lam s * trkH3_Hk φ N k z) * ‖Jc i z + Jext i z‖) ^ q *
            trkH3_Wcal m q k z) (volume : Measure (Fin k → Phase)) :=
        trkH3Close_integrable_flux_add (φ := φ) hφ (m := m) (N := N) (k := k)
          (q := q) (by omega : 1 ≤ N) hq2 (lam := lam) (s := s)
          (J1 := fun z => Jc i z) (J2 := fun z => Jext i z)
          (hJc_meas i) (hJext_meas i) hIntJc hIntJext
      have hJcNorm : trkH3_fluxNorm φ m N q lam s k (fun z => Jc i z) ≤
          trkH3_B b N * trkH3_Y φ m N b M0 T E k hk q α u Gfun mfun
            fIn W Z lam t s := by
        have hJc_bound_i : ∀ᵐ z ∂(volume : Measure (Fin k → Phase)),
            ‖Jc i z‖ ≤ trkH3_B b N *
              trkH3_hdens φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s z := by
          filter_upwards [hJc_bound] with z hz
          exact hz i
        exact trkH3_m6_fluxNorm_c_bound (φ := φ) hφ (m := m) (N := N)
          (by omega : 1 ≤ N) (b := b) (M0 := M0) (T := T) (E := E) (n := n)
          (k := k) hk (α := α) (u := u) (Gfun := Gfun) (mfun := mfun)
          (fIn := fIn) (W := W) (Z := Z) (t := t) (s := s) (q := q) hq2
          lam (J := fun z => Jc i z) (hJc_meas i) hJc_bound_i hYfin hB_nn
      have hfluxEq : trkH3_fluxNorm φ m N q lam s k (fun z => Jext i z) =
          trkH3_fluxNorm φ m N q lam s k
            (fun z => trkH3_m6_extProfile φ m N b M0 T E k hk1 α u Gfun mfun
              fIn W Z t s i z) := by
        unfold trkH3_fluxNorm
        congr 1
        refine integral_congr_ae ?_
        filter_upwards [hJext_eq_i] with z hz
        rw [hz]
      have hExtNorm : trkH3_fluxNorm φ m N q lam s k (fun z => Jext i z) ≤
          Cext * trkH3_a N *
            trkH3_Y φ m N b M0 T E (k + 1) hk1 q α u Gfun mfun fIn W Z lam t s := by
        rw [hfluxEq]
        exact hExtBound
      have hadd := trkH3_m6_fluxNorm_add_le (φ := φ) hφ (m := m) (N := N)
        (by omega : 1 ≤ N) hq2 lam s k (J1 := fun z => Jc i z)
        (J2 := fun z => Jext i z) (hJc_meas i) (hJext_meas i) hIntJc hIntJext hIntSum
      have hsum_le : trkH3_fluxNorm φ m N q lam s k (fun z => Jc i z) +
            trkH3_fluxNorm φ m N q lam s k (fun z => Jext i z) ≤
          trkH3_B b N * trkH3_Y φ m N b M0 T E k hk q α u Gfun mfun
              fIn W Z lam t s +
            Cext * trkH3_a N *
              trkH3_Y φ m N b M0 T E (k + 1) hk1 q α u Gfun mfun fIn W Z lam t s :=
        add_le_add hJcNorm hExtNorm
      have hif : (if hk1' : k + 1 ≤ n then
            trkH3_Y φ m N b M0 T E (k + 1) hk1' q α u Gfun mfun
              fIn W Z lam t s else 0) =
          trkH3_Y φ m N b M0 T E (k + 1) hk1 q α u Gfun mfun
            fIn W Z lam t s := by
        rw [dif_pos hk1]
      rw [hif]
      refine hadd.trans ?_
      refine hsum_le.trans ?_
      rw [add_le_add_iff_left]
      have hYnn : 0 ≤ trkH3_Y φ m N b M0 T E (k + 1) hk1 q α u Gfun mfun
          fIn W Z lam t s :=
        trkSupport_trkH3_Y_nonneg φ m N b M0 T E (k + 1) hk1 q α u Gfun mfun
          fIn W Z lam t s
      have hcoef : Cext * trkH3_a N ≤ C * trkH3_a N :=
        mul_le_mul_of_nonneg_right hCextle ha_pos.le
      exact mul_le_mul_of_nonneg_right hcoef hYnn
    · -- `k = n`: no exterior part, use the `c`-part bound
      have hkn : k = n := by omega
      have hnot : ¬ k + 1 ≤ n := by omega
      have hJm : Measurable (fun z => Jc i z + Jext i z) :=
        (hJc_meas i).add (hJext_meas i)
      have hJbound : ∀ᵐ z ∂(volume : Measure (Fin k → Phase)),
          ‖Jc i z + Jext i z‖ ≤ trkH3_B b N *
            trkH3_hdens φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s z := by
        filter_upwards [hJc_bound, hJext_zero i hkn] with z hz hz0
        have hz0' : Jext i z = (0 : Pos) := hz0
        rw [hz0']
        simpa using hz i
      have hcb := trkH3_m6_fluxNorm_c_bound (φ := φ) hφ (m := m) (N := N)
        (by omega : 1 ≤ N) (b := b) (M0 := M0) (T := T) (E := E) (n := n)
        (k := k) hk (α := α) (u := u) (Gfun := Gfun) (mfun := mfun)
        (fIn := fIn) (W := W) (Z := Z) (t := t) (s := s) (q := q) hq2
        lam (J := fun z => Jc i z + Jext i z) hJm hJbound hYfin hB_nn
      have hzero_if : (if hk1' : k + 1 ≤ n then
            trkH3_Y φ m N b M0 T E (k + 1) hk1' q α u Gfun mfun fIn W Z lam t s
          else 0) = 0 := by
        rw [dif_neg hnot]
      rw [hzero_if]
      simpa using hcb

end VPFPChaos.Tracking.H3Close
