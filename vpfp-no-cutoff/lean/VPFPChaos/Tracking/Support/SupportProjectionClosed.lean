module

public import VPFPChaos.Tracking.Support.SupportProjection
public import VPFPChaos.Tracking.Support.SupportWeights
public import VPFPChaos.Tracking.Support.SupportMeas
public import VPFPChaos.Tracking.Support.SupportY

/-!
# Support library for H2--H4: discharged H3/H4 projection estimates

These corollaries instantiate the repaired projected Hölder estimate with the stopped
marginal density `h_k` of the H3/H4 interfaces.  All measurability and nonnegativity
hypotheses on the density and on `𝔥_{k+j}` are supplied by `SupportMeas`; the only
remaining conditions are the usual data hypotheses, `trkH4_lamODE`, and (for the
`trkH3_Y`/`trkH4_Y` form) finiteness of the weighted `Y` moment.
-/

@[expose] public section

namespace VPFPChaos.Tracking.Support

open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal

set_option maxHeartbeats 800000 in
/-- **H3 projection, fully discharged `ENNReal` form** with constant `1`. -/
theorem trkSupport_trkH3_projection_enn
    {φ : Pos → ℝ} (hφ : Interface.trkH3_Mollifier φ)
    {m : ℝ} {N : ℕ} (hN : 2 ≤ N) {b M0 T : ℝ} {E : ℝ → Pos → Pos}
    {n : ℕ} {k : ℕ} (_hk : k ≤ n) {j : ℕ} (hkj : k + j ≤ n)
    {q : ℕ} (hq2 : 2 ≤ q) {α : ℝ} {u : ℝ → Phase → ℝ}
    {Gfun : ℝ → Phase → Pos} {mfun : ℝ → ℝ} {fIn : Phase → ℝ}
    {W : Measure C(ℝ≥0, Pos)} {Z : Config n × Noise n → ℝ → Config n}
    {lam : ℝ → ℝ} {t s : ℝ}
    (hlam : Interface.trkH4_lamODE lam T) (ht : t ∈ Icc (0 : ℝ) T)
    (hs : s ∈ Icc (0 : ℝ) t)
    {Φ : (Fin k → Phase) → (Fin j → Phase) → ℝ}
    (hΦ : ∀ z y, 0 ≤ Φ z y) (hΦm : Measurable (Function.uncurry Φ)) :
    (∫⁻ z : Fin k → Phase,
        (∫⁻ y : Fin j → Phase,
            ENNReal.ofReal (Real.exp (lam s * Interface.trkH3_Hk φ N k z) *
              Interface.trkH3_hdens φ m N b M0 T E (k + j) hkj α u Gfun mfun
                fIn W Z t s (Fin.append z y) * Φ z y)
            ∂(volume : Measure (Fin j → Phase))) ^ q *
          ENNReal.ofReal (Interface.trkH3_Wcal m q k z)
        ∂(volume : Measure (Fin k → Phase))) ^ (1 / (q : ℝ) : ℝ)
      ≤ (∫⁻ w : Fin (k + j) → Phase,
          ENNReal.ofReal (Real.exp (lam s * Interface.trkH3_Hk φ N (k + j) w) *
            Interface.trkH3_hdens φ m N b M0 T E (k + j) hkj α u Gfun mfun
              fIn W Z t s w) ^ q *
            ENNReal.ofReal (Interface.trkH3_Wcal m q (k + j) w)
          ∂(volume : Measure (Fin (k + j) → Phase))) ^ (1 / (q : ℝ) : ℝ)
        * (⨆ z : Fin k → Phase,
            (∫⁻ y : Fin j → Phase,
                ENNReal.ofReal ((Φ z y) ^ ((q : ℝ) / ((q : ℝ) - 1)) *
                  Interface.trkH3_wtensor m (lam T) j y)
                ∂(volume : Measure (Fin j → Phase)))
              ^ (1 / ((q : ℝ) / ((q : ℝ) - 1)) : ℝ)) := by
  have hsT : s ∈ Icc (0 : ℝ) T := ⟨hs.1, hs.2.trans ht.2⟩
  have hanti := trkSupport_lamODE_antitone hlam
  have hlam_le : lam T ≤ lam s :=
    hanti hsT ⟨le_trans hs.1 (le_trans hs.2 ht.2), le_rfl⟩ hsT.2
  have hlamS : 0 ≤ lam s := (hlam.1 s hsT).le
  have hN1 : 1 ≤ N := by omega
  refine trkSupport_projection_holder_hk_H3 (k := k) (j := j) (q := q) hq2
    (m := m) (lamS := lam s) (lamT := lam T) φ hφ N hN hlamS hlam_le
    (fun w => trkSupport_trkH3_hdens_nonneg φ m N b M0 T E (k + j) hkj α u Gfun
      mfun fIn W Z t s w)
    (trkSupport_trkH3_hdens_measurable φ m N b M0 T E (k + j) hkj α u Gfun
      mfun fIn W Z t s)
    hΦ hΦm (trkSupport_trkH3_Hk_measurable hφ hN1 (k + j))

set_option maxHeartbeats 800000 in
/-- **H3 projection in terms of `trkH3_Y`** with constant `1`, assuming the weighted
moment at `(k+j)` is finite. -/
theorem trkSupport_trkH3_projection_Y
    {φ : Pos → ℝ} (hφ : Interface.trkH3_Mollifier φ)
    {m : ℝ} {N : ℕ} (hN : 2 ≤ N) {b M0 T : ℝ} {E : ℝ → Pos → Pos}
    {n : ℕ} {k : ℕ} (hk : k ≤ n) {j : ℕ} (hkj : k + j ≤ n)
    {q : ℕ} (hq2 : 2 ≤ q) (hq : 0 < q) {α : ℝ} {u : ℝ → Phase → ℝ}
    {Gfun : ℝ → Phase → Pos} {mfun : ℝ → ℝ} {fIn : Phase → ℝ}
    {W : Measure C(ℝ≥0, Pos)} {Z : Config n × Noise n → ℝ → Config n}
    {lam : ℝ → ℝ} {t s : ℝ}
    (hlam : Interface.trkH4_lamODE lam T) (ht : t ∈ Icc (0 : ℝ) T)
    (hs : s ∈ Icc (0 : ℝ) t)
    {Φ : (Fin k → Phase) → (Fin j → Phase) → ℝ}
    (hΦ : ∀ z y, 0 ≤ Φ z y) (hΦm : Measurable (Function.uncurry Φ))
    (hfin : (∫⁻ w : Fin (k + j) → Phase,
      ENNReal.ofReal ((Real.exp (lam s * Interface.trkH3_Hk φ N (k + j) w) *
        Interface.trkH3_hdens φ m N b M0 T E (k + j) hkj α u Gfun mfun
          fIn W Z t s w) ^ q *
        Interface.trkH3_Wcal m q (k + j) w)
      ∂(volume : Measure (Fin (k + j) → Phase))) ≠ ⊤) :
    (∫⁻ z : Fin k → Phase,
        (∫⁻ y : Fin j → Phase,
            ENNReal.ofReal (Real.exp (lam s * Interface.trkH3_Hk φ N k z) *
              Interface.trkH3_hdens φ m N b M0 T E (k + j) hkj α u Gfun mfun
                fIn W Z t s (Fin.append z y) * Φ z y)
            ∂(volume : Measure (Fin j → Phase))) ^ q *
          ENNReal.ofReal (Interface.trkH3_Wcal m q k z)
        ∂(volume : Measure (Fin k → Phase))) ^ (1 / (q : ℝ) : ℝ)
      ≤ ENNReal.ofReal (Interface.trkH3_Y φ m N b M0 T E (k + j) hkj q α u Gfun
            mfun fIn W Z lam t s)
        * (⨆ z : Fin k → Phase,
            (∫⁻ y : Fin j → Phase,
                ENNReal.ofReal ((Φ z y) ^ ((q : ℝ) / ((q : ℝ) - 1)) *
                  Interface.trkH3_wtensor m (lam T) j y)
                ∂(volume : Measure (Fin j → Phase)))
              ^ (1 / ((q : ℝ) / ((q : ℝ) - 1)) : ℝ)) := by
  have hb := trkSupport_trkH3_projection_enn (φ := φ) (m := m) (N := N)
    (b := b) (M0 := M0) (T := T) (E := E) (n := n) (k := k) (_hk := hk)
    (j := j) (hkj := hkj) (q := q) (hq2 := hq2) (α := α) (u := u)
    (Gfun := Gfun) (mfun := mfun) (fIn := fIn) (W := W) (Z := Z)
    (lam := lam) (t := t) (s := s) hφ hN hlam ht hs hΦ hΦm
  have hN1 : 1 ≤ N := by omega
  have hY := trkSupport_trkH3_Y_ofReal_eq
    (φ := φ) (m := m) (N := N) (b := b) (M0 := M0) (T := T) (E := E)
    (n := n) (k := k + j) (hk := hkj) (q := q) hq (α := α) (u := u)
    (Gfun := Gfun) (mfun := mfun) (fIn := fIn) (W := W) (Z := Z)
    (lam := lam) (t := t) (s := s)
    (trkSupport_trkH3_Y_integrand_measurable hφ hN1 m b M0 T E (k + j) hkj q α
      u Gfun mfun fIn W Z lam t s) hfin
  rw [hY]
  simpa using hb

set_option maxHeartbeats 800000 in
/-- **H4 projection, fully discharged `ENNReal` form** with constant `1`. -/
theorem trkSupport_trkH4_projection_enn
    {φ : Pos → ℝ} (hφ : Interface.trkH4_Mollifier φ)
    {m : ℝ} {N : ℕ} (hN : 2 ≤ N) {b M0 T : ℝ} {E : ℝ → Pos → Pos}
    {n : ℕ} {k : ℕ} (_hk : k ≤ n) {j : ℕ} (hkj : k + j ≤ n)
    {q : ℕ} (hq2 : 2 ≤ q) {α : ℝ} {u : ℝ → Phase → ℝ}
    {Gfun : ℝ → Phase → Pos} {mfun : ℝ → ℝ} {fIn : Phase → ℝ}
    {W : Measure C(ℝ≥0, Pos)} {Z : Config n × Noise n → ℝ → Config n}
    {lam : ℝ → ℝ} {t s : ℝ}
    (hlam : Interface.trkH4_lamODE lam T) (ht : t ∈ Icc (0 : ℝ) T)
    (hs : s ∈ Icc (0 : ℝ) t)
    {Φ : (Fin k → Phase) → (Fin j → Phase) → ℝ}
    (hΦ : ∀ z y, 0 ≤ Φ z y) (hΦm : Measurable (Function.uncurry Φ)) :
    (∫⁻ z : Fin k → Phase,
        (∫⁻ y : Fin j → Phase,
            ENNReal.ofReal (Real.exp (lam s * Interface.trkH4_Hk φ N k z) *
              Interface.trkH4_hdens φ m N b M0 T E (k + j) hkj α u Gfun mfun
                fIn W Z t s (Fin.append z y) * Φ z y)
            ∂(volume : Measure (Fin j → Phase))) ^ q *
          ENNReal.ofReal (Interface.trkH4_Wcal m q k z)
        ∂(volume : Measure (Fin k → Phase))) ^ (1 / (q : ℝ) : ℝ)
      ≤ (∫⁻ w : Fin (k + j) → Phase,
          ENNReal.ofReal (Real.exp (lam s * Interface.trkH4_Hk φ N (k + j) w) *
            Interface.trkH4_hdens φ m N b M0 T E (k + j) hkj α u Gfun mfun
              fIn W Z t s w) ^ q *
            ENNReal.ofReal (Interface.trkH4_Wcal m q (k + j) w)
          ∂(volume : Measure (Fin (k + j) → Phase))) ^ (1 / (q : ℝ) : ℝ)
        * (⨆ z : Fin k → Phase,
            (∫⁻ y : Fin j → Phase,
                ENNReal.ofReal ((Φ z y) ^ ((q : ℝ) / ((q : ℝ) - 1)) *
                  Interface.trkH4_wtensor m (lam T) j y)
                ∂(volume : Measure (Fin j → Phase)))
              ^ (1 / ((q : ℝ) / ((q : ℝ) - 1)) : ℝ)) := by
  have hsT : s ∈ Icc (0 : ℝ) T := ⟨hs.1, hs.2.trans ht.2⟩
  have hanti := trkSupport_lamODE_antitone hlam
  have hlam_le : lam T ≤ lam s :=
    hanti hsT ⟨le_trans hs.1 (le_trans hs.2 ht.2), le_rfl⟩ hsT.2
  have hlamS : 0 ≤ lam s := (hlam.1 s hsT).le
  have hN1 : 1 ≤ N := by omega
  refine trkSupport_projection_holder_hk_H4 (k := k) (j := j) (q := q) hq2
    (m := m) (lamS := lam s) (lamT := lam T) φ hφ N hN hlamS hlam_le
    (fun w => trkSupport_trkH4_hdens_nonneg φ m N b M0 T E (k + j) hkj α u Gfun
      mfun fIn W Z t s w)
    (trkSupport_trkH4_hdens_measurable φ m N b M0 T E (k + j) hkj α u Gfun
      mfun fIn W Z t s)
    hΦ hΦm (trkSupport_trkH4_Hk_measurable hφ hN1 (k + j))

set_option maxHeartbeats 800000 in
/-- **H4 projection in terms of `trkH4_Y`** with constant `1`, assuming the weighted
moment at `(k+j)` is finite. -/
theorem trkSupport_trkH4_projection_Y
    {φ : Pos → ℝ} (hφ : Interface.trkH4_Mollifier φ)
    {m : ℝ} {N : ℕ} (hN : 2 ≤ N) {b M0 T : ℝ} {E : ℝ → Pos → Pos}
    {n : ℕ} {k : ℕ} (hk : k ≤ n) {j : ℕ} (hkj : k + j ≤ n)
    {q : ℕ} (hq2 : 2 ≤ q) (hq : 0 < q) {α : ℝ} {u : ℝ → Phase → ℝ}
    {Gfun : ℝ → Phase → Pos} {mfun : ℝ → ℝ} {fIn : Phase → ℝ}
    {W : Measure C(ℝ≥0, Pos)} {Z : Config n × Noise n → ℝ → Config n}
    {lam : ℝ → ℝ} {t s : ℝ}
    (hlam : Interface.trkH4_lamODE lam T) (ht : t ∈ Icc (0 : ℝ) T)
    (hs : s ∈ Icc (0 : ℝ) t)
    {Φ : (Fin k → Phase) → (Fin j → Phase) → ℝ}
    (hΦ : ∀ z y, 0 ≤ Φ z y) (hΦm : Measurable (Function.uncurry Φ))
    (hfin : (∫⁻ w : Fin (k + j) → Phase,
      ENNReal.ofReal ((Real.exp (lam s * Interface.trkH4_Hk φ N (k + j) w) *
        Interface.trkH4_hdens φ m N b M0 T E (k + j) hkj α u Gfun mfun
          fIn W Z t s w) ^ q *
        Interface.trkH4_Wcal m q (k + j) w)
      ∂(volume : Measure (Fin (k + j) → Phase))) ≠ ⊤) :
    (∫⁻ z : Fin k → Phase,
        (∫⁻ y : Fin j → Phase,
            ENNReal.ofReal (Real.exp (lam s * Interface.trkH4_Hk φ N k z) *
              Interface.trkH4_hdens φ m N b M0 T E (k + j) hkj α u Gfun mfun
                fIn W Z t s (Fin.append z y) * Φ z y)
            ∂(volume : Measure (Fin j → Phase))) ^ q *
          ENNReal.ofReal (Interface.trkH4_Wcal m q k z)
        ∂(volume : Measure (Fin k → Phase))) ^ (1 / (q : ℝ) : ℝ)
      ≤ ENNReal.ofReal (Interface.trkH4_Y φ m N b M0 T E (k + j) hkj q α u Gfun
            mfun fIn W Z lam t s)
        * (⨆ z : Fin k → Phase,
            (∫⁻ y : Fin j → Phase,
                ENNReal.ofReal ((Φ z y) ^ ((q : ℝ) / ((q : ℝ) - 1)) *
                  Interface.trkH4_wtensor m (lam T) j y)
                ∂(volume : Measure (Fin j → Phase)))
              ^ (1 / ((q : ℝ) / ((q : ℝ) - 1)) : ℝ)) := by
  have hb := trkSupport_trkH4_projection_enn (φ := φ) (m := m) (N := N)
    (b := b) (M0 := M0) (T := T) (E := E) (n := n) (k := k) (_hk := hk)
    (j := j) (hkj := hkj) (q := q) (hq2 := hq2) (α := α) (u := u)
    (Gfun := Gfun) (mfun := mfun) (fIn := fIn) (W := W) (Z := Z)
    (lam := lam) (t := t) (s := s) hφ hN hlam ht hs hΦ hΦm
  have hN1 : 1 ≤ N := by omega
  have hY := trkSupport_trkH4_Y_ofReal_eq
    (φ := φ) (m := m) (N := N) (b := b) (M0 := M0) (T := T) (E := E)
    (n := n) (k := k + j) (hk := hkj) (q := q) hq (α := α) (u := u)
    (Gfun := Gfun) (mfun := mfun) (fIn := fIn) (W := W) (Z := Z)
    (lam := lam) (t := t) (s := s)
    (trkSupport_trkH4_Y_integrand_measurable hφ hN1 m b M0 T E (k + j) hkj q α
      u Gfun mfun fIn W Z lam t s) hfin
  rw [hY]
  simpa using hb

end VPFPChaos.Tracking.Support
