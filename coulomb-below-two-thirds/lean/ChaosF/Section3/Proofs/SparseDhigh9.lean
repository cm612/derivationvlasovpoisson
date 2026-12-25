module

public import ChaosF.Section3.Proofs.SparseDhigh8
public import ChaosF.Section3.Proofs.SparseDhigh2
public import ChaosF.Section3.Proofs.SparseDlow6
public import ChaosF.Section3.Proofs.SparseMeas

/-! # Part F, Section 3: the high part, ninth part (integrability, the sum over cells, the splitting, sh_total)

`sh9_C` bounds `shCpart` by the cell sums (`sh7_cover`, `sh_V1`, `sh_V2`); `sh9_high` is the high part in the
PRE form; `sh9_split` splits `sparseSum = sdLow + shHigh`; `sh9_total` is the PRE form of the sparse sum. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF Sparse MeasureTheory Set Classical Filter Topology

variable {N : ℕ}

lemma sh9_fmin (F pl rel : ℝ) (h : pl < rel) : F * min rel pl / pl ^ 2 = F / pl := by
  rw [min_eq_right h.le]
  rcases eq_or_ne pl 0 with h0 | h0
  · simp [h0]
  · field_simp

lemma sh9_pl_ae {ζ : ℝ → ℝ} {c C₁ : ℝ} {m : ℕ} (P : Params) (A : Finset (Fin N)) (entry : Fin N → ℝ)
    (γ : ℝ → Config N) (f : ℝ → Fin N → Pos) (tf : ℝ) (hA : P.Admissible N c C₁ m) (hN : 4 ≤ N)
    (h0 : 0 ≤ tf) (htf : tf ≤ 2 * P.H) (hsys : IsSystem ζ P.ε A 0 tf γ f) {i j : Fin N} (hi : i ∈ A)
    (hj : j ∈ A) : AEMeasurable (fun t => pairLevel P A entry γ t i j) (volume.restrict (Icc 0 tf)) := by
  have hKm : ∀ k ∈ A, Measurable (fun t => level P A entry γ (min t (2 * P.H))
      (mark P.H 0 t (γ (Set.projIcc (0 : ℝ) tf h0 t : ℝ) k))) :=
    fun k hk => sm_Kt_meas P A entry γ c C₁ m hA (by omega) (ss_L2 hN) tf h0 k (sm_tame_cont h0 hsys hk)
  have hpairK := (hKm i hi).min (hKm j hj)
  have hpairEq : EqOn (fun t => pairLevel P A entry γ t i j) (fun t => min (level P A entry γ (min t (2 * P.H))
      (mark P.H 0 t (γ (Set.projIcc (0 : ℝ) tf h0 t : ℝ) i)))
      (level P A entry γ (min t (2 * P.H)) (mark P.H 0 t (γ (Set.projIcc (0 : ℝ) tf h0 t : ℝ) j))))
      (Icc 0 tf) := by
    intro t ht
    have e1 := sm_Kt_eq P A entry γ tf h0 htf i ht
    have e2 := sm_Kt_eq P A entry γ tf h0 htf j ht
    exact congrArg₂ min e1.symm e2.symm
  exact hpairK.aemeasurable.congr (ae_restrict_of_forall_mem measurableSet_Icc (fun t ht => (hpairEq ht).symm))

/-- The integrand `F/pl` of one pair, cut by `pl ≤ R`, `pl < rel` and a null-measurable extra condition. -/
lemma sh9_ind {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {c C₁ : ℝ} {m : ℕ} (P : Params) (A : Finset (Fin N))
    (entry : Fin N → ℝ) (γ : ℝ → Config N) (f : ℝ → Fin N → Pos) (tf : ℝ) (hA : P.Admissible N c C₁ m)
    (hN : 4 ≤ N) (h0 : 0 ≤ tf) (htf : tf ≤ 2 * P.H) (hsys : IsSystem ζ P.ε A 0 tf γ f) (R : ℝ)
    {i j : Fin N} (hi : i ∈ A) (hj : j ∈ A) (E : ℝ → Prop)
    (hE : NullMeasurableSet {t | E t} (volume.restrict (Icc 0 tf))) :
    IntegrableOn (fun t => if i < j ∧ pairLevel P A entry γ t i j ≤ R ∧
        pairLevel P A entry γ t i j < relSize P.H (γ t i) (γ t j) ∧ E t then
        pairF ζ P.ε (γ t) i j / pairLevel P A entry γ t i j else 0) (Icc 0 tf) := by
  have hG := sm_pair_int hζ P A entry γ f tf c C₁ m hA (by omega) (ss_L2 hN) h0 htf hsys R hi hj
  have hpl := sh9_pl_ae P A entry γ f tf hA hN h0 htf hsys hi hj
  have hrel : AEMeasurable (fun t => relSize P.H (γ t i) (γ t j)) (volume.restrict (Icc 0 tf)) :=
    (sci_rel hsys P.H hi hj).aemeasurable measurableSet_Icc
  have hS : NullMeasurableSet {t | pairLevel P A entry γ t i j < relSize P.H (γ t i) (γ t j) ∧ E t}
      (volume.restrict (Icc 0 tf)) := by
    rw [Set.setOf_and]
    exact (nullMeasurableSet_lt hpl hrel).inter hE
  have hI := hG.indicator₀ hS
  refine IntegrableOn.congr_fun hI (fun t _ => ?_) measurableSet_Icc
  by_cases hSt : pairLevel P A entry γ t i j < relSize P.H (γ t i) (γ t j) ∧ E t
  · rw [Set.indicator_of_mem hSt]
    by_cases hG' : i < j ∧ pairLevel P A entry γ t i j ≤ R
    · rw [if_pos hG', if_pos ⟨hG'.1, hG'.2, hSt.1, hSt.2⟩, sh9_fmin _ _ _ hSt.1]
    · rw [if_neg hG', if_neg (fun h => hG' ⟨h.1, h.2.1⟩)]
  · rw [Set.indicator_of_notMem hSt, if_neg (fun h => hSt ⟨h.2.2.1, h.2.2.2⟩)]

/-- The high integrand of the pair level below `R`, with `pl < rel`, is interval integrable. -/
lemma sh9_hI {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {c C₁ : ℝ} {m : ℕ} (P : Params) (A : Finset (Fin N))
    (entry : Fin N → ℝ) (γ : ℝ → Config N) (f : ℝ → Fin N → Pos) (tf : ℝ) (hA : P.Admissible N c C₁ m)
    (hN : 4 ≤ N) (h0 : 0 ≤ tf) (htf : tf ≤ 2 * P.H) (hsys : IsSystem ζ P.ε A 0 tf γ f) (R : ℝ) :
    IntervalIntegrable (fun t => ∑ i ∈ A, ∑ j ∈ A.filter (fun j => i < j ∧ pairLevel P A entry γ t i j ≤ R ∧
        pairLevel P A entry γ t i j < relSize P.H (γ t i) (γ t j)),
      pairF ζ P.ε (γ t) i j / pairLevel P A entry γ t i j) volume 0 tf := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le h0]
  simp only [Finset.sum_filter]
  refine integrable_finsetSum _ fun i hi => integrable_finsetSum _ fun j hj => ?_
  have key := sh9_ind hζ P A entry γ f tf hA hN h0 htf hsys R hi hj (fun _ => True)
    (MeasurableSet.univ.nullMeasurableSet)
  exact key.congr_fun (fun t _ => by split_ifs <;> simp_all) measurableSet_Icc

/-- The high integrand of part (c): the extra conditions `¬ (H W_r/2 ≤ |Δz|)` and `|Δv| < R_0`. -/
lemma sh9_hC {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {c C₁ : ℝ} {m : ℕ} (P : Params) (A : Finset (Fin N))
    (entry : Fin N → ℝ) (γ : ℝ → Config N) (f : ℝ → Fin N → Pos) (tf : ℝ) (hA : P.Admissible N c C₁ m)
    (hN : 4 ≤ N) (h0 : 0 ≤ tf) (htf : tf ≤ 2 * P.H) (hsys : IsSystem ζ P.ε A 0 tf γ f) (R : ℝ) :
    IntervalIntegrable (fun t => ∑ i ∈ A, ∑ j ∈ A.filter (fun j => i < j ∧ pairLevel P A entry γ t i j ≤ R ∧
        pairLevel P A entry γ t i j < relSize P.H (γ t i) (γ t j) ∧
        ¬ (P.H * P.Wr / 2 ≤ ‖(γ t i).1 - (γ t j).1‖) ∧ ‖(γ t i).2 - (γ t j).2‖ < P.R0 N),
      pairF ζ P.ε (γ t) i j / pairLevel P A entry γ t i j) volume 0 tf := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le h0]
  simp only [Finset.sum_filter]
  refine integrable_finsetSum _ fun i hi => integrable_finsetSum _ fun j hj => ?_
  have hx : AEMeasurable (fun t => ‖(γ t i).1 - (γ t j).1‖) (volume.restrict (Icc 0 tf)) :=
    ((((sci_pos hsys hi).1.sub (sci_pos hsys hj).1).norm)).aemeasurable measurableSet_Icc
  have hy : AEMeasurable (fun t => ‖(γ t i).2 - (γ t j).2‖) (volume.restrict (Icc 0 tf)) :=
    ((((sci_pos hsys hi).2.sub (sci_pos hsys hj).2).norm)).aemeasurable measurableSet_Icc
  have e1 : {t : ℝ | ¬ (P.H * P.Wr / 2 ≤ ‖(γ t i).1 - (γ t j).1‖)} =
      {t | ‖(γ t i).1 - (γ t j).1‖ < P.H * P.Wr / 2} := by
    ext t; simp
  have hE : NullMeasurableSet {t : ℝ | ¬ (P.H * P.Wr / 2 ≤ ‖(γ t i).1 - (γ t j).1‖) ∧
      ‖(γ t i).2 - (γ t j).2‖ < P.R0 N} (volume.restrict (Icc 0 tf)) := by
    rw [Set.setOf_and, e1]
    exact (nullMeasurableSet_lt hx aemeasurable_const).inter (nullMeasurableSet_lt hy aemeasurable_const)
  exact (sh9_ind hζ P A entry γ f tf hA hN h0 htf hsys R hi hj _ hE).congr_fun
    (fun t _ => by split_ifs <;> simp_all) measurableSet_Icc

lemma sh9_fam_V_int {ζ : ℝ → ℝ} (hζ : Cutoff ζ) (P : Params) (N : ℕ) {A : Finset (Fin N)} (entry : Fin N → ℝ)
    (γ : ℝ → Config N) (f : ℝ → Fin N → Pos) {tf : ℝ} (h0 : 0 ≤ tf) (hε : 0 < P.ε)
    (hsys : IsSystem ζ P.ε A 0 tf γ f) (V : ℝ) (M : ℝ) :
    IntervalIntegrable (fun t => ∑ q ∈ st_ctr V M, shFam ζ P A entry γ tf t V q) volume 0 tf := by
  have := IntervalIntegrable.sum (st_ctr V M) (fun q _ => sh8_fam_int ζ hζ P N entry γ f h0 hε hsys V q)
  convert this using 1
  funext t
  simp only [Finset.sum_apply]

/-- The sparse sum splits as the low part (`rel ≤ pl`) plus the high part (`pl < rel`). -/
lemma sh9_split (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (P : Params) (N : ℕ) (hN : 4 ≤ N) {c C₁ : ℝ} {m : ℕ}
    (hA : P.Admissible N c C₁ m) (A : Finset (Fin N)) (entry : Fin N → ℝ) (γ : ℝ → Config N)
    (f : ℝ → Fin N → Pos) (tf : ℝ) (h0 : 0 ≤ tf) (htf : tf ≤ 2 * P.H) (hsys : IsSystem ζ P.ε A 0 tf γ f)
    (R : ℝ) :
    sparseSum ζ P A entry γ tf R = sdLow ζ P A entry γ tf R + shHigh ζ P A entry γ tf R := by
  have hg := sm_D hζ P A entry γ f tf c C₁ m hA (by omega) (ss_L2 hN) h0 htf hsys R
  have hgI : IntervalIntegrable (fun t => ∑ i ∈ A, ∑ j ∈ A.filter (fun j => i < j ∧ pairLevel P A entry γ t i j ≤ R),
      pairF ζ P.ε (γ t) i j * min (relSize P.H (γ t i) (γ t j)) (pairLevel P A entry γ t i j) /
        pairLevel P A entry γ t i j ^ 2) volume 0 tf :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le h0).2 hg
  have hbI := sh9_hI hζ P A entry γ f tf hA hN h0 htf hsys R
  have hpt : ∀ t : ℝ, (∑ i ∈ A, ∑ j ∈ A.filter (fun j => i < j ∧ pairLevel P A entry γ t i j ≤ R),
      pairF ζ P.ε (γ t) i j * min (relSize P.H (γ t i) (γ t j)) (pairLevel P A entry γ t i j) /
        pairLevel P A entry γ t i j ^ 2) =
      (∑ i ∈ A, ∑ j ∈ A.filter (fun j => i < j ∧ pairLevel P A entry γ t i j ≤ R ∧
        relSize P.H (γ t i) (γ t j) ≤ pairLevel P A entry γ t i j),
        pairF ζ P.ε (γ t) i j * relSize P.H (γ t i) (γ t j) / pairLevel P A entry γ t i j ^ 2) +
      (∑ i ∈ A, ∑ j ∈ A.filter (fun j => i < j ∧ pairLevel P A entry γ t i j ≤ R ∧
        pairLevel P A entry γ t i j < relSize P.H (γ t i) (γ t j)),
        pairF ζ P.ε (γ t) i j / pairLevel P A entry γ t i j) := by
    intro t
    simp only [Finset.sum_filter]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h1 : i < j ∧ pairLevel P A entry γ t i j ≤ R
    · by_cases h2 : relSize P.H (γ t i) (γ t j) ≤ pairLevel P A entry γ t i j
      · have h3 : ¬ pairLevel P A entry γ t i j < relSize P.H (γ t i) (γ t j) := not_lt.2 h2
        rw [if_pos h1, if_pos ⟨h1.1, h1.2, h2⟩, if_neg (fun h => h3 h.2.2), min_eq_left h2, add_zero]
      · have h3 : pairLevel P A entry γ t i j < relSize P.H (γ t i) (γ t j) := not_le.1 h2
        rw [if_pos h1, if_neg (fun h => h2 h.2.2), if_pos ⟨h1.1, h1.2, h3⟩, zero_add,
          sh9_fmin _ _ _ h3]
    · rw [if_neg h1, if_neg (fun h => h1 ⟨h.1, h.2.1⟩), if_neg (fun h => h1 ⟨h.1, h.2.1⟩), add_zero]
  have haI : IntervalIntegrable (fun t => ∑ i ∈ A, ∑ j ∈ A.filter (fun j => i < j ∧ pairLevel P A entry γ t i j ≤ R ∧
        relSize P.H (γ t i) (γ t j) ≤ pairLevel P A entry γ t i j),
        pairF ζ P.ε (γ t) i j * relSize P.H (γ t i) (γ t j) / pairLevel P A entry γ t i j ^ 2) volume 0 tf := by
    have hfun : (fun t => ∑ i ∈ A, ∑ j ∈ A.filter (fun j => i < j ∧ pairLevel P A entry γ t i j ≤ R ∧
        relSize P.H (γ t i) (γ t j) ≤ pairLevel P A entry γ t i j),
        pairF ζ P.ε (γ t) i j * relSize P.H (γ t i) (γ t j) / pairLevel P A entry γ t i j ^ 2) =
        fun t => (∑ i ∈ A, ∑ j ∈ A.filter (fun j => i < j ∧ pairLevel P A entry γ t i j ≤ R),
          pairF ζ P.ε (γ t) i j * min (relSize P.H (γ t i) (γ t j)) (pairLevel P A entry γ t i j) /
            pairLevel P A entry γ t i j ^ 2) -
          (∑ i ∈ A, ∑ j ∈ A.filter (fun j => i < j ∧ pairLevel P A entry γ t i j ≤ R ∧
            pairLevel P A entry γ t i j < relSize P.H (γ t i) (γ t j)),
            pairF ζ P.ε (γ t) i j / pairLevel P A entry γ t i j) := by
      funext t
      have := hpt t
      show _ = _ - _
      linarith
    rw [hfun]
    exact hgI.sub hbI
  unfold sparseSum sdLow shHigh
  rw [← intervalIntegral.integral_add haI hbI]
  congr 1
  funext t
  exact hpt t

/-- The part (c) of the high part, bounded by the cell sums of the sizes `V ∈ ss_sizes P N (2 R₀)`. -/
theorem sh9_C (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (ν c C₀ C₁ : ℝ) (m : ℕ) (hν : 0 < ν) (hc : 0 < c)
    (hC₀ : 0 ≤ C₀) (hC₁ : 1 ≤ C₁)
    (hLA : ∀ ν' C₀' : ℝ, 0 < ν' → 0 < C₀' → ∀ m' : ℕ, LineAction ζ ν' C₀' m') :
    ∃ M₁ : ℕ, ∀ M₀ : ℕ, M₁ ≤ M₀ → ∃ C : ℝ, 0 < C ∧ ∃ m' N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 4 ≤ N →
      ∀ P : Params, P.ν = ν → P.Admissible N c C₁ m → ∀ tf ∈ Icc (0 : ℝ) (2 * P.H),
      ∀ (A : Finset (Fin N)) (entry : Fin N → ℝ) (γ : ℝ → Config N) (f : ℝ → Fin N → Pos),
      Given ζ P A entry γ f tf C₀ m → ∀ R : ℝ, P.Rflat N ≤ R → logScale N ^ 15 * R ≤ P.R1 N →
        shCpart ζ P A entry γ tf R ≤
          C * logScale N ^ m' * (N : ℝ) ^ (-ν) * (P.k + calZ ζ P A entry γ f tf M₀ (logScale N ^ 12 * R)) := by
  obtain ⟨M₁, hbox⟩ := sh8_box ζ ν c C₁ C₀ m hν.le hc.le
  refine ⟨M₁, fun M₀ hM₀ => ?_⟩
  obtain ⟨Cv1, hCv1, m1, N1, h1⟩ := sh_V1 ζ hζ ν c C₀ C₁ m hν hc hC₀ hC₁ hLA M₀
  obtain ⟨Cv2, hCv2, m2, N2, h2⟩ := sh_V2 ζ hζ ν c C₀ C₁ m hν hc hC₀ hC₁ hLA M₀
  obtain ⟨Nb, hb⟩ := hbox M₀ hM₀
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hK : 0 < 2 * ((m + 1 : ℕ) : ℝ) / Real.log 2 + 3 := by
    have : 0 ≤ 2 * ((m + 1 : ℕ) : ℝ) / Real.log 2 := div_nonneg (by positivity) hlog.le
    linarith
  refine ⟨(2 * ((m + 1 : ℕ) : ℝ) / Real.log 2 + 3) * (Cv1 + Cv2), mul_pos hK (by linarith),
    max m1 m2 + 1, ⌈3 * C₁⌉₊ + N1 + N2 + Nb + 4, fun N hN hN4 P hP hA tf htf A entry γ f hG R hR hRL => ?_⟩
  rw [← hP]
  have hN2 : 2 ≤ N := by omega
  have hbig : 3 * C₁ ≤ (N : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈3 * C₁⌉₊ ≤ N))
  obtain ⟨hp, hk', hε, hH, hWr, hW⟩ := hA.pos
  have hPν : 0 ≤ P.ν := by rw [hP]; exact hν.le
  have hL1 : 1 ≤ logScale N := st_logScale_one hN2
  have hL0 : 0 ≤ logScale N := by linarith
  have hR1pos : 0 < P.R1 N := sn_R1_pos P N hN2 hW
  have h0 : 0 ≤ tf := htf.1
  have htf2 : tf ≤ 2 * P.H := htf.2
  have hsys := hG.system
  have hRm : P.Rmax N ≤ (N : ℝ) ^ (2 * (m + 1)) * P.Wr := sd_Rmax_le P hc.le hN2 hA hbig
  have hRmpos : 0 < P.Rmax N := by
    unfold Params.Rmax
    exact mul_pos (sn_pow_pos hN2 _) (sn_R0_pos P N hN2 hp (by linarith) hW hWr)
  have hcard : ((ss_sizes P N (2 * P.R0 N)).card : ℝ) ≤
      (2 * ((m + 1 : ℕ) : ℝ) / Real.log 2 + 3) * logScale N :=
    ss_card P N hN2 (2 * P.R0 N) (m + 1) hWr hRmpos hRm
  have hZ : 0 ≤ calZ ζ P A entry γ f tf M₀ (logScale N ^ 12 * R) :=
    calZ_nonneg ζ P A entry γ f tf M₀ _ hWr hH hR1pos hε h0
  have hk0 : 0 ≤ P.k := by linarith
  have hNν : 0 ≤ (N : ℝ) ^ (-P.ν) := Real.rpow_nonneg (by positivity) _
  have hX : 0 ≤ (N : ℝ) ^ (-P.ν) * (P.k + calZ ζ P A entry γ f tf M₀ (logScale N ^ 12 * R)) :=
    mul_nonneg hNν (by linarith)
  have hVb : ∀ V ∈ ss_sizes P N (2 * P.R0 N),
      ∫ t in (0 : ℝ)..tf, ∑ q ∈ st_ctr V ((N : ℝ) ^ M₀), shFam ζ P A entry γ tf t V q ≤
        (Cv1 + Cv2) * logScale N ^ (max m1 m2) * (N : ℝ) ^ (-P.ν) *
          (P.k + calZ ζ P A entry γ f tf M₀ (logScale N ^ 12 * R)) := by
    intro V hV
    obtain ⟨hIs, hV2R⟩ := (ss_mem P N (2 * P.R0 N) V hWr).1 hV
    have hVpos : 0 < V := ss_pos P N (2 * P.R0 N) V hWr hV
    have hc1 : ∀ x : ℝ, 0 ≤ x → Cv1 * x ≤ (Cv1 + Cv2) * x := fun x hx =>
      mul_le_mul_of_nonneg_right (by linarith) hx
    have hc2 : ∀ x : ℝ, 0 ≤ x → Cv2 * x ≤ (Cv1 + Cv2) * x := fun x hx =>
      mul_le_mul_of_nonneg_right (by linarith) hx
    have hL5 : (0 : ℝ) < logScale N ^ 5 := by positivity
    by_cases hf : logScale N ^ 5 * V ≤ P.R1 N
    · have e : (fun t => ∑ q ∈ st_ctr V ((N : ℝ) ^ M₀), shFam ζ P A entry γ tf t V q) =
          fun t => ∑ q ∈ st_ctr V ((N : ℝ) ^ M₀), (if 0 ≤ t ∧ t ≤ st_T1 P A entry γ tf V q then
            2 / (V * P.Wr) * shPhi ζ P.ε A γ P.H 0 V q t else 0) := by
        funext t
        apply Finset.sum_congr rfl
        intro q _
        unfold shFam
        rw [if_pos hf]
      rw [e]
      have hA1 := h1 N (by omega) hN4 P hP hA tf htf A entry γ f hG R hR hRL V hIs hf
      have hm : logScale N ^ m1 ≤ logScale N ^ (max m1 m2) := pow_le_pow_right₀ hL1 (le_max_left _ _)
      have hcm : Cv1 * logScale N ^ m1 ≤ (Cv1 + Cv2) * logScale N ^ (max m1 m2) :=
        (mul_le_mul_of_nonneg_left hm hCv1.le).trans (hc1 _ (by positivity))
      calc _ ≤ Cv1 * logScale N ^ m1 * (N : ℝ) ^ (-P.ν) * (P.k + calZ ζ P A entry γ f tf M₀ (logScale N ^ 12 * R)) :=
          hA1.trans_eq (by rw [hP])
        _ = (Cv1 * logScale N ^ m1) * ((N : ℝ) ^ (-P.ν) * (P.k + calZ ζ P A entry γ f tf M₀ (logScale N ^ 12 * R))) := by ring
        _ ≤ ((Cv1 + Cv2) * logScale N ^ (max m1 m2)) * ((N : ℝ) ^ (-P.ν) * (P.k + calZ ζ P A entry γ f tf M₀ (logScale N ^ 12 * R))) :=
          mul_le_mul_of_nonneg_right hcm hX
        _ = _ := by ring
    · have hlt : P.R1 N / logScale N ^ 5 < V := by
        rw [div_lt_iff₀ hL5]
        linarith [not_le.1 hf, mul_comm (logScale N ^ 5) V]
      have e : (fun t => ∑ q ∈ st_ctr V ((N : ℝ) ^ M₀), shFam ζ P A entry γ tf t V q) =
          fun t => ∑ n ∈ Finset.range (⌊tf / P.HV N V⌋₊ + 1), ∑ q ∈ st_ctr V ((N : ℝ) ^ M₀),
            (if (n : ℝ) * P.HV N V ≤ t ∧ t ≤ st_T2 P A entry γ tf V n q then
              2 / (V * P.Wr) * shPhi ζ P.ε A γ (P.HV N V) ((n : ℝ) * P.HV N V) V q t else 0) := by
        funext t
        simp only [shFam, if_neg hf]
        exact Finset.sum_comm
      rw [e]
      have hA2 := h2 N (by omega) hN4 P hP hA tf htf A entry γ f hG R hR hRL V hIs hlt hV2R
      have hm : logScale N ^ m2 ≤ logScale N ^ (max m1 m2) := pow_le_pow_right₀ hL1 (le_max_right _ _)
      have hcm : Cv2 * logScale N ^ m2 ≤ (Cv1 + Cv2) * logScale N ^ (max m1 m2) :=
        (mul_le_mul_of_nonneg_left hm hCv2.le).trans (hc2 _ (by positivity))
      calc _ ≤ Cv2 * logScale N ^ m2 * (N : ℝ) ^ (-P.ν) * (P.k + calZ ζ P A entry γ f tf M₀ (logScale N ^ 12 * R)) :=
          hA2.trans_eq (by rw [hP])
        _ = (Cv2 * logScale N ^ m2) * ((N : ℝ) ^ (-P.ν) * (P.k + calZ ζ P A entry γ f tf M₀ (logScale N ^ 12 * R))) := by ring
        _ ≤ ((Cv1 + Cv2) * logScale N ^ (max m1 m2)) * ((N : ℝ) ^ (-P.ν) * (P.k + calZ ζ P A entry γ f tf M₀ (logScale N ^ 12 * R))) :=
          mul_le_mul_of_nonneg_right hcm hX
        _ = _ := by ring
  have hpt : ∀ t ∈ Icc (0 : ℝ) tf,
      (∑ i ∈ A, ∑ j ∈ A.filter (fun j => i < j ∧ pairLevel P A entry γ t i j ≤ R ∧
        pairLevel P A entry γ t i j < relSize P.H (γ t i) (γ t j) ∧
        ¬ (P.H * P.Wr / 2 ≤ ‖(γ t i).1 - (γ t j).1‖) ∧ ‖(γ t i).2 - (γ t j).2‖ < P.R0 N),
        pairF ζ P.ε (γ t) i j / pairLevel P A entry γ t i j) ≤
      ∑ V ∈ ss_sizes P N (2 * P.R0 N), ∑ q ∈ st_ctr V ((N : ℝ) ^ M₀), shFam ζ P A entry γ tf t V q := by
    intro t ht
    obtain ⟨hM1, hM2⟩ := hb N (by omega) hN4 P hP hA tf htf A entry γ f hG t ht
    exact sh7_cover ζ hζ P N hN4 hA hc.le hPν A entry γ tf R ((N : ℝ) ^ M₀) t h0 htf2 ht hRL hM1 hM2
  have hf_int := sh9_hC hζ P A entry γ f tf hA hN4 h0 htf2 hsys R
  have hg_int : IntervalIntegrable (fun t => ∑ V ∈ ss_sizes P N (2 * P.R0 N),
      ∑ q ∈ st_ctr V ((N : ℝ) ^ M₀), shFam ζ P A entry γ tf t V q) volume 0 tf := by
    have := IntervalIntegrable.sum (ss_sizes P N (2 * P.R0 N))
      (fun V _ => sh9_fam_V_int hζ P N entry γ f h0 hε hsys V ((N : ℝ) ^ M₀))
    convert this using 1
    funext t
    simp only [Finset.sum_apply]
  have hmain := intervalIntegral.integral_mono_on h0 hf_int hg_int hpt
  have hsum : ∫ t in (0 : ℝ)..tf, ∑ V ∈ ss_sizes P N (2 * P.R0 N), ∑ q ∈ st_ctr V ((N : ℝ) ^ M₀),
      shFam ζ P A entry γ tf t V q =
      ∑ V ∈ ss_sizes P N (2 * P.R0 N), ∫ t in (0 : ℝ)..tf, ∑ q ∈ st_ctr V ((N : ℝ) ^ M₀),
        shFam ζ P A entry γ tf t V q := by
    exact intervalIntegral.integral_finsetSum (fun V _ => sh9_fam_V_int hζ P N entry γ f h0 hε hsys V ((N : ℝ) ^ M₀))
  have hBnn : 0 ≤ (Cv1 + Cv2) * logScale N ^ (max m1 m2) * (N : ℝ) ^ (-P.ν) *
      (P.k + calZ ζ P A entry γ f tf M₀ (logScale N ^ 12 * R)) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (pow_nonneg hL0 _)) hNν) (by linarith)
  calc shCpart ζ P A entry γ tf R ≤ _ := hmain
    _ = ∑ V ∈ ss_sizes P N (2 * P.R0 N), ∫ t in (0 : ℝ)..tf, ∑ q ∈ st_ctr V ((N : ℝ) ^ M₀),
        shFam ζ P A entry γ tf t V q := hsum
    _ ≤ ∑ V ∈ ss_sizes P N (2 * P.R0 N), (Cv1 + Cv2) * logScale N ^ (max m1 m2) * (N : ℝ) ^ (-P.ν) *
          (P.k + calZ ζ P A entry γ f tf M₀ (logScale N ^ 12 * R)) := Finset.sum_le_sum hVb
    _ = ((ss_sizes P N (2 * P.R0 N)).card : ℝ) * ((Cv1 + Cv2) * logScale N ^ (max m1 m2) * (N : ℝ) ^ (-P.ν) *
          (P.k + calZ ζ P A entry γ f tf M₀ (logScale N ^ 12 * R))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((2 * ((m + 1 : ℕ) : ℝ) / Real.log 2 + 3) * logScale N) * ((Cv1 + Cv2) * logScale N ^ (max m1 m2) *
          (N : ℝ) ^ (-P.ν) * (P.k + calZ ζ P A entry γ f tf M₀ (logScale N ^ 12 * R))) :=
        mul_le_mul_of_nonneg_right hcard hBnn
    _ = (2 * ((m + 1 : ℕ) : ℝ) / Real.log 2 + 3) * (Cv1 + Cv2) * logScale N ^ (max m1 m2 + 1) *
          (N : ℝ) ^ (-P.ν) * (P.k + calZ ζ P A entry γ f tf M₀ (logScale N ^ 12 * R)) := by ring

/-- The high part in the PRE form (the shape of `sd_low`). -/
theorem sh9_high (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (ν c C₀ C₁ : ℝ) (m : ℕ) (hν : 0 < ν) (hc : 0 < c)
    (hC₀ : 0 ≤ C₀) (hC₁ : 1 ≤ C₁)
    (hLA : ∀ ν' C₀' : ℝ, 0 < ν' → 0 < C₀' → ∀ m' : ℕ, LineAction ζ ν' C₀' m') :
    ∃ M₁ : ℕ, ∀ M₀ : ℕ, M₁ ≤ M₀ → ∃ C : ℝ, 0 < C ∧ ∃ m' N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 4 ≤ N →
      ∀ P : Params, P.ν = ν → P.Admissible N c C₁ m → ∀ tf ∈ Icc (0 : ℝ) (2 * P.H),
      ∀ (A : Finset (Fin N)) (entry : Fin N → ℝ) (γ : ℝ → Config N) (f : ℝ → Fin N → Pos),
      Given ζ P A entry γ f tf C₀ m → ∀ R : ℝ, P.Rflat N ≤ R → logScale N ^ 15 * R ≤ P.R1 N →
        shHigh ζ P A entry γ tf R ≤
          C * logScale N ^ m' * (N : ℝ) ^ (-ν) * (P.k + calZ ζ P A entry γ f tf M₀ (logScale N ^ 12 * R)) := by
  obtain ⟨M₁, hC⟩ := sh9_C ζ hζ ν c C₀ C₁ m hν hc hC₀ hC₁ hLA
  refine ⟨M₁, fun M₀ hM₀ => ?_⟩
  obtain ⟨Cc, hCc, mc, Nc, hcp⟩ := hC M₀ hM₀
  refine ⟨64 + C₀ + Cc, by linarith, max mc m, Nc, fun N hN hN4 P hP hA tf htf A entry γ f hG R hR hRL => ?_⟩
  rw [← hP]
  have hN2 : 2 ≤ N := by omega
  obtain ⟨hp, hk', hε, hH, hWr, hW⟩ := hA.pos
  have hPν : 0 ≤ P.ν := by rw [hP]; exact hν.le
  have hL1 : 1 ≤ logScale N := st_logScale_one hN2
  have hL0 : 0 ≤ logScale N := by linarith
  have hR1pos : 0 < P.R1 N := sn_R1_pos P N hN2 hW
  have h0 : 0 ≤ tf := htf.1
  have htf2 : tf ≤ 2 * P.H := htf.2
  have hsys := hG.system
  have hsplit := sh_split_le hζ hN4 hc.le hPν hA hC₀ hL0 hG htf R
    (sh9_hI hζ P A entry γ f tf hA hN4 h0 htf2 hsys R) (sh9_hC hζ P A entry γ f tf hA hN4 h0 htf2 hsys R)
  have hcp' : shCpart ζ P A entry γ tf R ≤ Cc * logScale N ^ mc * (N : ℝ) ^ (-P.ν) *
      (P.k + calZ ζ P A entry γ f tf M₀ (logScale N ^ 12 * R)) :=
    (hcp N (by omega) hN4 P hP hA tf htf A entry γ f hG R hR hRL).trans_eq (by rw [hP])
  have hZ : 0 ≤ calZ ζ P A entry γ f tf M₀ (logScale N ^ 12 * R) :=
    calZ_nonneg ζ P A entry γ f tf M₀ _ hWr hH hR1pos hε h0
  have hk0 : 0 ≤ P.k := by linarith
  have hNν : 0 ≤ (N : ℝ) ^ (-P.ν) := Real.rpow_nonneg (by positivity) _
  set Z := calZ ζ P A entry γ f tf M₀ (logScale N ^ 12 * R) with hZdef
  set Λ := logScale N ^ (max mc m) with hΛdef
  set Y := (N : ℝ) ^ (-P.ν) * (P.k + Z) with hYdef
  have hY0 : 0 ≤ Y := mul_nonneg hNν (by linarith)
  have hΛ0 : 0 ≤ Λ := pow_nonneg hL0 _
  have hΛ1 : 1 ≤ Λ := one_le_pow₀ hL1
  have hLm : logScale N ^ m ≤ Λ := pow_le_pow_right₀ hL1 (le_max_right _ _)
  have hLmc : logScale N ^ mc ≤ Λ := pow_le_pow_right₀ hL1 (le_max_left _ _)
  have hkN : P.k * (N : ℝ) ^ (-P.ν) ≤ Y := by
    have e : Y = P.k * (N : ℝ) ^ (-P.ν) + (N : ℝ) ^ (-P.ν) * Z := by rw [hYdef]; ring
    rw [e]
    nlinarith [mul_nonneg hNν hZ]
  have hkY : P.k * (N : ℝ) ^ (-P.ν) ≤ Λ * Y := le_trans hkN (le_mul_of_one_le_left hY0 hΛ1)
  have t1 : 64 * P.k * (N : ℝ) ^ (-P.ν) ≤ 64 * (Λ * Y) := by
    have e : 64 * P.k * (N : ℝ) ^ (-P.ν) = 64 * (P.k * (N : ℝ) ^ (-P.ν)) := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_left hkY (by norm_num)
  have t2 : C₀ * logScale N ^ m * P.k * (N : ℝ) ^ (-P.ν) ≤ C₀ * (Λ * Y) := by
    have e : C₀ * logScale N ^ m * P.k * (N : ℝ) ^ (-P.ν) =
        C₀ * (logScale N ^ m * (P.k * (N : ℝ) ^ (-P.ν))) := by ring
    rw [e]
    apply mul_le_mul_of_nonneg_left _ hC₀
    exact (mul_le_mul_of_nonneg_right hLm (mul_nonneg hk0 hNν)).trans (mul_le_mul_of_nonneg_left hkN hΛ0)
  have t3 : Cc * logScale N ^ mc * (N : ℝ) ^ (-P.ν) * (P.k + Z) ≤ Cc * (Λ * Y) := by
    have e : Cc * logScale N ^ mc * (N : ℝ) ^ (-P.ν) * (P.k + Z) = Cc * (logScale N ^ mc * Y) := by
      rw [hYdef]; ring
    rw [e]
    apply mul_le_mul_of_nonneg_left _ hCc.le
    exact mul_le_mul_of_nonneg_right hLmc hY0
  calc shHigh ζ P A entry γ tf R ≤ 64 * P.k * (N : ℝ) ^ (-P.ν) + C₀ * logScale N ^ m * P.k * (N : ℝ) ^ (-P.ν) +
        shCpart ζ P A entry γ tf R := hsplit
    _ ≤ 64 * (Λ * Y) + C₀ * (Λ * Y) + Cc * (Λ * Y) := by linarith [t1, t2, t3, hcp']
    _ = (64 + C₀ + Cc) * Λ * (N : ℝ) ^ (-P.ν) * (P.k + Z) := by rw [hYdef]; ring

/-- The sparse sum in the PRE form: the low part plus the high part. -/
theorem sh9_total (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (ν c C₀ C₁ : ℝ) (m : ℕ) (hν : 0 < ν) (hc : 0 < c)
    (hC₀ : 0 ≤ C₀) (hC₁ : 1 ≤ C₁)
    (hLA : ∀ ν' C₀' : ℝ, 0 < ν' → 0 < C₀' → ∀ m' : ℕ, LineAction ζ ν' C₀' m') :
    ∃ M₁ : ℕ, ∀ M₀ : ℕ, M₁ ≤ M₀ → ∃ C : ℝ, 0 < C ∧ ∃ m' N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 4 ≤ N →
      ∀ P : Params, P.ν = ν → P.Admissible N c C₁ m → ∀ tf ∈ Icc (0 : ℝ) (2 * P.H),
      ∀ (A : Finset (Fin N)) (entry : Fin N → ℝ) (γ : ℝ → Config N) (f : ℝ → Fin N → Pos),
      Given ζ P A entry γ f tf C₀ m → ∀ R : ℝ, P.Wr ≤ R → P.Rflat N ≤ R → logScale N ^ 15 * R ≤ P.R1 N →
        sparseSum ζ P A entry γ tf R ≤
          C * logScale N ^ m' * (N : ℝ) ^ (-ν) * (P.k + calZ ζ P A entry γ f tf M₀ (logScale N ^ 12 * R)) := by
  obtain ⟨M1, h1⟩ := sd_low ζ hζ ν c C₀ C₁ m hν hc hC₀ hC₁ hLA
  obtain ⟨M2, h2⟩ := sh9_high ζ hζ ν c C₀ C₁ m hν hc hC₀ hC₁ hLA
  refine ⟨max M1 M2, fun M₀ hM₀ => ?_⟩
  obtain ⟨C1, hC1, m1, N1, hh1⟩ := h1 M₀ (le_trans (le_max_left _ _) hM₀)
  obtain ⟨C2, hC2, m2, N2, hh2⟩ := h2 M₀ (le_trans (le_max_right _ _) hM₀)
  refine ⟨C1 + C2, by linarith, max m1 m2, N1 + N2 + 4,
    fun N hN hN4 P hP hA tf htf A entry γ f hG R hWR hRf hRL => ?_⟩
  rw [← hP]
  have hN2 : 2 ≤ N := by omega
  obtain ⟨hp, hk', hε, hH, hWr, hW⟩ := hA.pos
  have h0 : 0 ≤ tf := htf.1
  have hsys := hG.system
  rw [sh9_split ζ hζ P N hN4 hA A entry γ f tf h0 htf.2 hsys R]
  have e1 : sdLow ζ P A entry γ tf R ≤ C1 * logScale N ^ m1 * (N : ℝ) ^ (-P.ν) *
      (P.k + calZ ζ P A entry γ f tf M₀ (logScale N ^ 12 * R)) :=
    (hh1 N (by omega) hN4 P hP hA tf htf A entry γ f hG R hWR hRL).trans_eq (by rw [hP])
  have e2 : shHigh ζ P A entry γ tf R ≤ C2 * logScale N ^ m2 * (N : ℝ) ^ (-P.ν) *
      (P.k + calZ ζ P A entry γ f tf M₀ (logScale N ^ 12 * R)) :=
    (hh2 N (by omega) hN4 P hP hA tf htf A entry γ f hG R hRf hRL).trans_eq (by rw [hP])
  have hR1pos : 0 < P.R1 N := sn_R1_pos P N hN2 hW
  have hZ : 0 ≤ calZ ζ P A entry γ f tf M₀ (logScale N ^ 12 * R) :=
    calZ_nonneg ζ P A entry γ f tf M₀ _ hWr hH hR1pos hε h0
  have hL1 : 1 ≤ logScale N := st_logScale_one hN2
  have hNν : 0 ≤ (N : ℝ) ^ (-P.ν) := Real.rpow_nonneg (by positivity) _
  set Z := calZ ζ P A entry γ f tf M₀ (logScale N ^ 12 * R) with hZdef
  set Y := (N : ℝ) ^ (-P.ν) * (P.k + Z) with hYdef
  have hY0 : 0 ≤ Y := mul_nonneg hNν (by linarith)
  have hm1 : logScale N ^ m1 ≤ logScale N ^ (max m1 m2) := pow_le_pow_right₀ hL1 (le_max_left _ _)
  have hm2 : logScale N ^ m2 ≤ logScale N ^ (max m1 m2) := pow_le_pow_right₀ hL1 (le_max_right _ _)
  have q1 : C1 * logScale N ^ m1 * Y ≤ C1 * logScale N ^ (max m1 m2) * Y :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm1 hC1.le) hY0
  have q2 : C2 * logScale N ^ m2 * Y ≤ C2 * logScale N ^ (max m1 m2) * Y :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm2 hC2.le) hY0
  have eA : C1 * logScale N ^ m1 * (N : ℝ) ^ (-P.ν) * (P.k + Z) = C1 * logScale N ^ m1 * Y := by
    rw [hYdef]; ring
  have eB : C2 * logScale N ^ m2 * (N : ℝ) ^ (-P.ν) * (P.k + Z) = C2 * logScale N ^ m2 * Y := by
    rw [hYdef]; ring
  have eR : (C1 + C2) * logScale N ^ (max m1 m2) * (N : ℝ) ^ (-P.ν) * (P.k + Z) =
      (C1 + C2) * logScale N ^ (max m1 m2) * Y := by
    rw [hYdef]; ring
  rw [eR]
  rw [eA] at e1
  rw [eB] at e2
  nlinarith [q1, q2, e1, e2]

end ChaosF.Proofs
