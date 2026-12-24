module

public import ChaosF.Section3.Proofs.SparseLevel
public import ChaosF.Section3.Proofs.SparseCellInt

/-! # Part F, Section 3: measurability and integrability of the objects of the sparse sum

The level `t ↦ K_t(z)` is nondecreasing in `t` and `1/1000`-Lipschitz in `z` (for `t ≤ 2H`); by joint measurability of such
functions the level along a continuous path is measurable (`sm_level_meas`).  The integrand of `sparseSum` is then integrable
on `[0, t_f]` (`sm_D`), each pair term being bounded (the level is at least `W_r`) and measurable. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF Sparse MeasureTheory Set Classical Filter Topology

variable {N : ℕ}

/-- A function on a normed space which is `1/1000`-Lipschitz is continuous. -/
lemma sm_lip_cont {f : Phase → ℝ} (h : ∀ z z' : Phase, |f z - f z'| ≤ ‖z - z'‖ / 1000) : Continuous f := by
  refine Metric.continuous_iff.2 (fun b ε hε => ⟨1000 * ε / 2, by positivity, fun a ha => ?_⟩)
  rw [Real.dist_eq]
  have h1 := h a b
  have h2 : ‖a - b‖ = dist a b := (dist_eq_norm a b).symm
  have h3 : dist a b < 1000 * ε / 2 := ha
  linarith

/-- The level at time `min t (2H)` is monotone in `t`. -/
lemma sm_mono (P : Params) (A : Finset (Fin N)) (entry : Fin N → ℝ) (γ : ℝ → Config N) (z : Phase)
    (hWr : 0 < P.Wr) (hH : 0 < P.H) (hR : 0 < P.R1 N) :
    Monotone (fun t => level P A entry γ (min t (2 * P.H)) z) := by
  intro t t' htt'
  exact sl_mono P A entry γ (min_le_min htt' le_rfl) z hWr hH hR

/-- Joint measurability of the level along a continuous path (Carathéodory argument). -/
lemma sm_level_meas (P : Params) (A : Finset (Fin N)) (entry : Fin N → ℝ) (γ : ℝ → Config N) (c C₁ : ℝ) (m : ℕ)
    (hA : P.Admissible N c C₁ m) (hN : 2 ≤ N) (hL : 3 ≤ logScale N ^ 2)
    (Z : ℝ → Phase) (hZ : Continuous Z) :
    Measurable (fun t => level P A entry γ (min t (2 * P.H)) (Z t)) := by
  obtain ⟨-, -, -, hH, hWr, hW⟩ := hA.pos
  have hR := R1_pos (N := N) P hN hW
  have hcont : ∀ t : ℝ, Continuous (fun z : Phase => level P A entry γ (min t (2 * P.H)) z) := by
    intro t
    apply sm_lip_cont
    intro z z'
    exact sl_lip P A entry γ c C₁ m hA hN hL (min t (2 * P.H)) (min_le_right _ _) z z'
  have hmeas : ∀ z : Phase, Measurable (fun t => level P A entry γ (min t (2 * P.H)) z) :=
    fun z => (sm_mono P A entry γ z hWr hH hR).measurable
  have hU : Measurable (Function.uncurry fun (z : Phase) (t : ℝ) => level P A entry γ (min t (2 * P.H)) z) :=
    measurable_uncurry_of_continuous_of_measurable hcont hmeas
  exact hU.comp (hZ.measurable.prodMk measurable_id)

/-- The path `γ ∘ π` (with `π` the projection on `[0, t_f]`) is continuous on `ℝ`. -/
lemma sm_tame_cont {ζ : ℝ → ℝ} {ε : ℝ} {A : Finset (Fin N)} {tf : ℝ} {γ : ℝ → Config N} {f : ℝ → Fin N → Pos}
    (h0 : 0 ≤ tf) (hsys : IsSystem ζ ε A 0 tf γ f) {i : Fin N} (hi : i ∈ A) :
    Continuous (fun t : ℝ => γ (Set.projIcc (0 : ℝ) tf h0 t : ℝ) i) :=
  (sci_gamma hsys hi).comp_continuous (f := fun t : ℝ => (Set.projIcc (0 : ℝ) tf h0 t : ℝ))
    (continuous_subtype_val.comp continuous_projIcc) (fun t => (Set.projIcc (0 : ℝ) tf h0 t).2)

/-- The tamed level `K̃_i(t) = K_t(mark_t(γ(π t) i))`, measurable in `t`. -/
lemma sm_Kt_meas (P : Params) (A : Finset (Fin N)) (entry : Fin N → ℝ) (γ : ℝ → Config N) (c C₁ : ℝ) (m : ℕ)
    (hA : P.Admissible N c C₁ m) (hN : 2 ≤ N) (hL : 3 ≤ logScale N ^ 2) (tf : ℝ) (h0 : 0 ≤ tf) (i : Fin N)
    (hcont : Continuous (fun t : ℝ => γ (Set.projIcc (0 : ℝ) tf h0 t : ℝ) i)) :
    Measurable (fun t => level P A entry γ (min t (2 * P.H)) (mark P.H 0 t (γ (Set.projIcc (0 : ℝ) tf h0 t : ℝ) i))) := by
  have h1 : Continuous (fun t : ℝ => (γ (Set.projIcc (0 : ℝ) tf h0 t : ℝ) i).1) := continuous_fst.comp hcont
  have h2 : Continuous (fun t : ℝ => (γ (Set.projIcc (0 : ℝ) tf h0 t : ℝ) i).2) := continuous_snd.comp hcont
  apply sm_level_meas P A entry γ c C₁ m hA hN hL (fun t => mark P.H 0 t (γ (Set.projIcc (0 : ℝ) tf h0 t : ℝ) i))
  unfold mark
  fun_prop

lemma sm_Kt_eq (P : Params) (A : Finset (Fin N)) (entry : Fin N → ℝ) (γ : ℝ → Config N) (tf : ℝ) (h0 : 0 ≤ tf)
    (htf : tf ≤ 2 * P.H) (i : Fin N) :
    EqOn (fun t => level P A entry γ (min t (2 * P.H)) (mark P.H 0 t (γ (Set.projIcc (0 : ℝ) tf h0 t : ℝ) i)))
      (fun t => level P A entry γ t (mark P.H 0 t (γ t i))) (Icc 0 tf) := by
  intro t ht
  have hm : min t (2 * P.H) = t := min_eq_left (le_trans ht.2 htf)
  have hp : (Set.projIcc (0 : ℝ) tf h0 t : ℝ) = t := by
    rw [Set.projIcc_of_mem h0 ht]
  simp only [hm, hp]

/-- Bounds of `min(u,K)/K²` for `0 ≤ u`, `W_r ≤ K`. -/
lemma sm_m_bounds {u K Wr : ℝ} (hu : 0 ≤ u) (hWr : 0 < Wr) (hK : Wr ≤ K) :
    0 ≤ min u K / K ^ 2 ∧ min u K / K ^ 2 ≤ 1 / Wr := by
  have hK0 : 0 < K := lt_of_lt_of_le hWr hK
  constructor
  · exact div_nonneg (le_min hu (by linarith)) (sq_nonneg K)
  · rw [div_le_div_iff₀ (by positivity) hWr]
    nlinarith [mul_le_mul_of_nonneg_right (min_le_right u K) hWr.le,
      mul_le_mul_of_nonneg_left hK hK0.le, min_le_right u K]

/-- An integrable bounded integrand with a measurable indicator. -/
lemma sm_ite_int {a b : ℝ} (g : ℝ → ℝ) (Q : ℝ → Prop) [DecidablePred Q]
    (hg : AEStronglyMeasurable g (volume.restrict (Icc a b))) (C : ℝ) (hb : ∀ t ∈ Icc a b, |g t| ≤ C)
    (hQ : MeasurableSet (Icc a b ∩ {t | Q t})) :
    IntegrableOn (fun t => if Q t then g t else 0) (Icc a b) := by
  have hI : IntegrableOn g (Icc a b) := by
    refine Integrable.mono' (integrable_const C) hg ?_
    exact ae_restrict_of_forall_mem measurableSet_Icc (fun t ht => by
      rw [Real.norm_eq_abs]; exact hb t ht)
  have h1 := hI.indicator hQ
  refine h1.congr_fun ?_ measurableSet_Icc
  intro t ht
  by_cases h : Q t <;> simp [Set.indicator, h, ht]

/-- `relSize` is nonnegative. -/
lemma sm_relSize_nonneg {H : ℝ} (hH : 0 < H) (z z' : Phase) : 0 ≤ relSize H z z' := by
  unfold relSize
  positivity

/-- The integrand of one pair `i < j` of `sparseSum` with the cut `K_ij ≤ R` is integrable on `[0, t_f]`. -/
lemma sm_pair_int {ζ : ℝ → ℝ} (hζ : Cutoff ζ) (P : Params) (A : Finset (Fin N)) (entry : Fin N → ℝ) (γ : ℝ → Config N)
    (f : ℝ → Fin N → Pos) (tf : ℝ) (c C₁ : ℝ) (m : ℕ) (hA : P.Admissible N c C₁ m) (hN : 2 ≤ N)
    (hL : 3 ≤ logScale N ^ 2) (h0 : 0 ≤ tf) (htf : tf ≤ 2 * P.H) (hsys : IsSystem ζ P.ε A 0 tf γ f) (R : ℝ)
    {i j : Fin N} (hi : i ∈ A) (hj : j ∈ A) :
    IntegrableOn (fun t => if i < j ∧ pairLevel P A entry γ t i j ≤ R then
      pairF ζ P.ε (γ t) i j * min (relSize P.H (γ t i) (γ t j)) (pairLevel P A entry γ t i j) /
        pairLevel P A entry γ t i j ^ 2 else 0) (Icc 0 tf) := by
  have hcontζ : ContinuousOn ζ (Ici 0) := hζ.smooth.continuousOn
  have hε : 0 < P.ε := hA.pos.2.2.1
  have hH : 0 < P.H := hA.pos.2.2.2.1
  have hWr : 0 < P.Wr := hA.pos.2.2.2.2.1
  have hW : 0 < P.W := hA.pos.2.2.2.2.2
  have hR := R1_pos (N := N) P hN hW
  have hKm : ∀ k ∈ A, Measurable (fun t => level P A entry γ (min t (2 * P.H))
      (mark P.H 0 t (γ (Set.projIcc (0 : ℝ) tf h0 t : ℝ) k))) :=
    fun k hk => sm_Kt_meas P A entry γ c C₁ m hA hN hL tf h0 k (sm_tame_cont h0 hsys hk)
  have hpairK : Measurable (fun t => min (level P A entry γ (min t (2 * P.H))
      (mark P.H 0 t (γ (Set.projIcc (0 : ℝ) tf h0 t : ℝ) i)))
      (level P A entry γ (min t (2 * P.H)) (mark P.H 0 t (γ (Set.projIcc (0 : ℝ) tf h0 t : ℝ) j)))) :=
    (hKm i hi).min (hKm j hj)
  have hpairEq : EqOn (fun t => pairLevel P A entry γ t i j) (fun t => min (level P A entry γ (min t (2 * P.H))
      (mark P.H 0 t (γ (Set.projIcc (0 : ℝ) tf h0 t : ℝ) i)))
      (level P A entry γ (min t (2 * P.H)) (mark P.H 0 t (γ (Set.projIcc (0 : ℝ) tf h0 t : ℝ) j))))
      (Icc 0 tf) := by
    intro t ht
    have e1 := sm_Kt_eq P A entry γ tf h0 htf i ht
    have e2 := sm_Kt_eq P A entry γ tf h0 htf j ht
    exact congrArg₂ min e1.symm e2.symm
  have hK_ae : AEMeasurable (fun t => pairLevel P A entry γ t i j) (volume.restrict (Icc 0 tf)) :=
    hpairK.aemeasurable.congr (ae_restrict_of_forall_mem measurableSet_Icc (fun t ht => (hpairEq ht).symm))
  have hpF : AEMeasurable (fun t => pairF ζ P.ε (γ t) i j) (volume.restrict (Icc 0 tf)) :=
    (sci_pairF hcontζ hε hsys hi hj).aemeasurable measurableSet_Icc
  have hrel : AEMeasurable (fun t => relSize P.H (γ t i) (γ t j)) (volume.restrict (Icc 0 tf)) :=
    (sci_rel hsys P.H hi hj).aemeasurable measurableSet_Icc
  have hg_ae : AEMeasurable (fun t => pairF ζ P.ε (γ t) i j * min (relSize P.H (γ t i) (γ t j))
      (pairLevel P A entry γ t i j) / pairLevel P A entry γ t i j ^ 2) (volume.restrict (Icc 0 tf)) :=
    ((hpF.mul (hrel.min hK_ae)).div (hK_ae.pow_const 2))
  obtain ⟨Bp, hBp⟩ := isCompact_Icc.exists_bound_of_continuousOn (sci_pairF hcontζ hε hsys hi hj)
  have hb : ∀ t ∈ Icc 0 tf, |pairF ζ P.ε (γ t) i j * min (relSize P.H (γ t i) (γ t j))
      (pairLevel P A entry γ t i j) / pairLevel P A entry γ t i j ^ 2| ≤ Bp * (1 / P.Wr) := by
    intro t ht
    have hK : P.Wr ≤ pairLevel P A entry γ t i j :=
      le_min (sl_ge P A entry γ _ _ hWr hH hR) (sl_ge P A entry γ _ _ hWr hH hR)
    obtain ⟨hm0, hm1⟩ := sm_m_bounds (sm_relSize_nonneg hH _ _) hWr hK
    have hBt := hBp t ht
    rw [Real.norm_eq_abs] at hBt
    have hBp0 : 0 ≤ Bp := le_trans (abs_nonneg _) hBt
    rw [mul_div_assoc, abs_mul, abs_of_nonneg hm0]
    exact mul_le_mul hBt hm1 hm0 hBp0
  have hQ : MeasurableSet (Icc 0 tf ∩ {t | i < j ∧ pairLevel P A entry γ t i j ≤ R}) := by
    by_cases hij : i < j
    · have hS : Icc 0 tf ∩ {t | pairLevel P A entry γ t i j ≤ R} =
          Icc 0 tf ∩ {t | min (level P A entry γ (min t (2 * P.H))
            (mark P.H 0 t (γ (Set.projIcc (0 : ℝ) tf h0 t : ℝ) i)))
            (level P A entry γ (min t (2 * P.H)) (mark P.H 0 t (γ (Set.projIcc (0 : ℝ) tf h0 t : ℝ) j))) ≤ R} := by
        ext t
        simp only [Set.mem_inter_iff, Set.mem_setOf_eq]
        constructor
        · rintro ⟨ht, h⟩
          refine ⟨ht, ?_⟩
          have e := hpairEq ht
          dsimp only at e
          rw [← e]
          exact h
        · rintro ⟨ht, h⟩
          refine ⟨ht, ?_⟩
          have e := hpairEq ht
          dsimp only at e
          rw [e]
          exact h
      have hset : MeasurableSet (Icc 0 tf ∩ {t | min (level P A entry γ (min t (2 * P.H))
            (mark P.H 0 t (γ (Set.projIcc (0 : ℝ) tf h0 t : ℝ) i)))
            (level P A entry γ (min t (2 * P.H)) (mark P.H 0 t (γ (Set.projIcc (0 : ℝ) tf h0 t : ℝ) j))) ≤ R}) :=
        measurableSet_Icc.inter (measurableSet_le hpairK measurable_const)
      simp only [hij, true_and]
      rw [hS]
      exact hset
    · simp [hij]
  exact sm_ite_int _ (fun t => i < j ∧ pairLevel P A entry γ t i j ≤ R) hg_ae.aestronglyMeasurable
    (Bp * (1 / P.Wr)) hb hQ

/-- **Integrability of the integrand of `sparseSum`** on `[0, t_f]`. -/
lemma sm_D {ζ : ℝ → ℝ} (hζ : Cutoff ζ) (P : Params) (A : Finset (Fin N)) (entry : Fin N → ℝ) (γ : ℝ → Config N)
    (f : ℝ → Fin N → Pos) (tf : ℝ) (c C₁ : ℝ) (m : ℕ) (hA : P.Admissible N c C₁ m) (hN : 2 ≤ N)
    (hL : 3 ≤ logScale N ^ 2) (h0 : 0 ≤ tf) (htf : tf ≤ 2 * P.H) (hsys : IsSystem ζ P.ε A 0 tf γ f) (R : ℝ) :
    IntegrableOn (fun t => ∑ i ∈ A, ∑ j ∈ A.filter (fun j => i < j ∧ pairLevel P A entry γ t i j ≤ R),
      pairF ζ P.ε (γ t) i j * min (relSize P.H (γ t i) (γ t j)) (pairLevel P A entry γ t i j) /
        pairLevel P A entry γ t i j ^ 2) (Icc 0 tf) := by
  simp only [Finset.sum_filter]
  exact integrable_finsetSum _ fun i hi => integrable_finsetSum _ fun j hj =>
    sm_pair_int hζ P A entry γ f tf c C₁ m hA hN hL h0 htf hsys R hi hj

end ChaosF.Proofs
