module

public import ChaosF.Section3.Proofs.RfDefs
public import ChaosF.Section3.Proofs.HistoryCont

/-! # Part F, Section 3: the refined estimate `rf_row` from its pieces (FILE RfFinal, prefix `rf_`) -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 S3.Entries MeasureTheory Set Classical Filter Topology

variable {N : ℕ}

lemma rf_f_nonneg (P : rf_Par) (hε : 0 < P.ε) (B : rf_Box) (hU : 0 ≤ B.U) (ha : 0 ≤ B.a)
    (γ : ℝ → Config N) (i : Fin N) (u : ℝ) : 0 ≤ rf_f P B γ i u := by
  unfold rf_f cp_Qp
  refine add_nonneg (mul_nonneg (div_nonneg hU (sq_nonneg _)) (mul_nonneg (sq_nonneg _) ?_))
    (Finset.sum_nonneg fun _ _ => inv_nonneg.2 ha)
  refine Finset.sum_nonneg fun m _ => Finset.sum_nonneg fun e _ => div_nonneg ?_ ?_
  · unfold cp_be; exact (mx_be_pos _).le
  · exact add_nonneg hε.le (norm_nonneg _)

/-- The density is integrable on every part of `[0,T]`. -/
lemma rf_f_int (P : rf_Par) (hε : 0 < P.ε) (B : rf_Box) (γ : ℝ → Config N) {T : ℝ} (i : Fin N)
    (hx : ContinuousOn (fun u => (γ u i).1) (Icc 0 T)) (hv : ContinuousOn (fun u => (γ u i).2) (Icc 0 T))
    (hX : ∀ m ∈ B.M, ∀ e ∈ B.𝒞 m, Continuous (B.X m e)) :
    IntegrableOn (rf_f P B γ i) (Icc 0 T) := by
  set F : ℕ → ℝ → ℝ := fun m u => B.U / B.s ^ 2 * (B.s ^ 2 * ∑ e ∈ B.𝒞 m,
    cp_be B.a B.w (B.σ m) u e (γ u i).1 (γ u i).2 / (P.ε + ‖(γ u i).1 - B.X m e u‖)) + B.a⁻¹ with hF
  have e : rf_f P B γ i = fun u => ∑ m ∈ B.M, (Ico (B.σ m) (B.σ' m)).indicator (F m) u := by
    funext u
    unfold rf_f cp_Qp
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_filter]
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases h : u ∈ Ico (B.σ m) (B.σ' m)
    · rw [ite_eq_left h, Set.indicator_of_mem h]
    · rw [ite_eq_right h, Set.indicator_of_notMem h]
  rw [e]
  refine integrable_finsetSum _ fun m hm => Integrable.indicator ?_ measurableSet_Ico
  refine ContinuousOn.integrableOn_Icc ?_
  refine ContinuousOn.add (continuousOn_const.mul (continuousOn_const.mul ?_)) continuousOn_const
  refine continuousOn_finsetSum _ fun e he => ContinuousOn.div ?_ ?_ ?_
  · unfold cp_be
    refine mx_be_contDiff.continuous.comp_continuousOn (ContinuousOn.sub ?_ continuousOn_const)
    refine ContinuousOn.prodMk ((continuous_const_smul _).comp_continuousOn (hx.sub ?_))
      ((continuous_const_smul _).comp_continuousOn hv)
    exact ContinuousOn.smul (f := fun u => u - B.σ m) (continuousOn_id.sub continuousOn_const) hv
  · exact continuousOn_const.add (hx.sub (hX m hm e he).continuousOn).norm
  · intro u _
    have := norm_nonneg ((γ u i).1 - B.X m e u)
    exact (by linarith : 0 < P.ε + ‖(γ u i).1 - B.X m e u‖).ne'

theorem rf_row_of (htent : rf_tentStmt) (hshort : rf_shortStmt) (hkin : rf_kinStmt) (hnu : rf_nuStmt)
    (hpairs : rf_pairsStmt) : rf_rowStmt := by
  obtain ⟨Cn, hCn, hnu⟩ := hnu
  refine ⟨24000000 * Cn, by positivity, ?_⟩
  intro N ζ P A γ T B J0 k Λ C1 Ea ev Xm Vb ρ K hζ hn hΛ hsys hcard hγ hvel htp hrow hkp hbox
  obtain ⟨H, hH⟩ := htent N ζ P A γ T B J0 k C1 Ea ev Xm K hζ hn hsys hcard hvel
  have hP := hn.par
  have hτ0 : 0 < P.τ0 := div_pos hP.ε_pos hP.W_pos
  have hη : 0 < P.eta := hP.eta_pos
  have hk : 0 ≤ k := le_trans zero_le_one hn.one_le_k
  have hlk : P.lam * k ≤ 1 := hn.lam_k.trans hP.eta_le
  have hL0 : 0 ≤ logScale N := le_trans (by norm_num) hn.logN
  set Cs : ℝ := 10000 * Λ / P.eta ^ 2 with hCs
  set Ck : ℝ := 2000 * Λ with hCk
  set Bn : ℝ := Cn * logScale N ^ 13 * max 1 B.U with hBn
  have hCs0 : 0 ≤ Cs := div_nonneg (by linarith) (sq_nonneg _)
  have hCk0 : 0 ≤ Ck := by positivity
  have hBn0 : 0 ≤ Bn := mul_nonneg (mul_nonneg hCn.le (pow_nonneg hL0 _))
    (le_trans zero_le_one (le_max_left _ _))
  have hS : ∀ h : ℝ, 1 ≤ h → h ≤ P.J → ∀ S : Finset (Fin N × ℤ), (∀ p ∈ S, rf_isShort P A T H h p.1 p.2) →
      (S.card : ℝ) ≤ Cs * k * h ^ 3 := by
    intro h h1 hJ S hS
    refine (hshort N ζ P A γ T H B J0 k C1 Ea ev Xm ρ (Λ * k ^ 2) K hζ hn hsys hH htp hrow h h1 hJ S hS).trans ?_
    have e : 10000 * (Λ * k ^ 2) * P.lam * h ^ 3 / P.eta ^ 2 = Cs * k * h ^ 3 * (P.lam * k) := by
      rw [hCs]; ring
    rw [e]
    refine mul_le_of_le_one_right (mul_nonneg (mul_nonneg hCs0 hk) (pow_nonneg (by linarith) _)) hlk
  have hK : ∀ h R : ℝ, 0 < h → h ≤ P.J → 1 ≤ R → ∀ S : Finset (Fin N × Fin N × ℤ),
      (∀ p ∈ S, rf_isKin P A γ T H h R p.1 p.2.1 p.2.2) → (S.card : ℝ) ≤ Ck * k ^ 2 * R * max 1 h := by
    intro h R h0 hJ hR S hS
    refine (hkin N ζ P A γ T H B J0 k C1 Ea ev Xm (Λ * k ^ 2) K hζ hn hsys hH hkp h R h0 hJ hR S hS).trans
      (le_of_eq ?_)
    rw [hCk]; ring
  have h3J : 0 ≤ 3 * P.J * P.τ0 := mul_nonneg (mul_nonneg (by norm_num) (le_trans zero_le_one hP.one_le_J)) hτ0.le
  have hα0 : 0 ≤ B.α := h3J.trans hbox.central.1
  have hβT : B.β ≤ T := by linarith [hbox.central.2]
  have hf0 : ∀ i ∈ A, ∀ u, 0 ≤ rf_f P B γ i u := fun i _ u =>
    rf_f_nonneg P hP.ε_pos B hbox.U_pos.le hbox.a_pos.le γ i u
  have hfi : ∀ i ∈ A, IntervalIntegrable (rf_f P B γ i) volume B.α B.β := by
    intro i _
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hbox.le]
    refine (rf_f_int P hP.ε_pos B γ (T := T) i ?_ ?_ (fun m hm e he => (hbox.cont m hm e he).1)).mono_set
      (Icc_subset_Icc hα0 hβT)
    · exact fun u hu => (hsys.position i (Finset.mem_univ _) u hu).continuousWithinAt
    · exact fun u hu => (hsys.velocity i (Finset.mem_univ _) u hu).continuousWithinAt
  have hE : ∀ τ ∈ B.E, τ ∈ Icc B.α B.β := by
    intro τ hτ
    unfold rf_Box.E rf_Box.M at hτ
    rcases Finset.mem_union.1 hτ with h | h
    · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 h
      refine ⟨?_, hbox.n_le m (Finset.mem_range.1 hm)⟩
      exact le_add_of_nonneg_right (mul_nonneg m.cast_nonneg hbox.a_pos.le)
    · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 h
      refine ⟨le_min hbox.le ?_, min_le_left _ _⟩
      exact le_add_of_nonneg_right (mul_nonneg (by positivity) hbox.a_pos.le)
  have hN : ∀ i ∈ A, ∀ h : ℝ, 0 < h → h ≤ P.J → ∀ q : ℤ, (∃ t ∈ rf_cell P.τ0 h q, t ∈ rf_central P T ∧ h ≤ H i t) →
      rf_nu B.α B.β h P.τ0 q (rf_f P B γ i) B.E ≤ Bn * (1 + J0 * min 1 (1 / h)) := fun i hi h h0 hJ q hq =>
    hnu N ζ P A γ T H B J0 k C1 Ea ev Xm Vb K hζ hn hsys hγ hbox hH i hi h h0 hJ q hq
  have key := hpairs N ζ P A γ T H B J0 k C1 Ea ev Xm Cs Ck Bn B.α B.β K (rf_f P B γ) B.E hζ hn hsys hcard hγ hH
    hCs0 hCk0 hBn0 hS hK hbox.le hbox.central.1 hbox.central.2 hE hf0 hfi hN
  refine key.trans (add_le_add le_rfl ?_)
  have hJ0 : 0 ≤ P.J := le_trans zero_le_one hP.one_le_J
  have hsum : Cs + Ck ≤ 12000 * (Λ / P.eta ^ 2) := by
    have h1 : Λ ≤ Λ / P.eta ^ 2 := by
      rw [le_div_iff₀ (pow_pos hη 2)]
      exact mul_le_of_le_one_right hΛ (pow_le_one₀ hη.le hP.eta_le)
    have e : Cs = 10000 * (Λ / P.eta ^ 2) := by rw [hCs]; ring
    rw [e, hCk]; linarith
  have hX : 0 ≤ 2000 * ((K : ℝ) + 1) ^ 2 := by positivity
  calc 2000 * ((K : ℝ) + 1) ^ 2 * (Cs + Ck) * Bn * k * P.J
      ≤ 2000 * ((K : ℝ) + 1) ^ 2 * (12000 * (Λ / P.eta ^ 2)) * Bn * k * P.J := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum hX) hBn0) hk) hJ0
    _ = _ := by rw [hBn]; ring

/-! ## The fields of `Work.FixedBounds` and `tent_unif` in the form used by the pieces -/

/-- `FixedBounds.row` gives `rf_RowProp`. -/
lemma rf_row_prop {ζ : ℝ → ℝ} {Pw : Work.Pars} {A : Finset (Fin N)} {γ : ℝ → Config N} {T Λ : ℝ}
    (hfb : Work.FixedBounds ζ Pw A γ T Λ) (P : rf_Par) (hW : Pw.U = P.W) (hε : Pw.ε = P.ε) (hW0 : P.W ≠ 0)
    (hlam : P.lam ≠ 0) (hs : Work.s Pw N ^ 2 = P.lam * P.W ^ 2) :
    rf_RowProp P (logScale N ^ (-(18 / sigmaStar))) A γ T (Λ * Pw.k ^ 2) := by
  unfold rf_RowProp rf_Lout
  have h := hfb.row
  rw [hW, hε, hs] at h
  refine h.trans (le_of_eq ?_)
  unfold rf_Par.τ0
  field_simp

/-- `FixedBounds.kinetic` gives `rf_KinProp`. -/
lemma rf_kin_prop {ζ : ℝ → ℝ} {Pw : Work.Pars} {A : Finset (Fin N)} {γ : ℝ → Config N} {T Λ : ℝ}
    (hfb : Work.FixedBounds ζ Pw A γ T Λ) (P : rf_Par) (hW : Pw.U = P.W) (hε : Pw.ε = P.ε) :
    rf_KinProp P A γ T (Λ * Pw.k ^ 2) := by
  intro R hR
  have h := hfb.kinetic R (by rw [hε]; exact hR)
  rw [hW] at h
  exact h

/-- The conclusion of `tent_unif` gives `rf_TentProp`. -/
lemma rf_tent_prop {Pw : Work.Pars} {A : Finset (Fin N)} {γ : ℝ → Config N} {T : ℝ} (P : rf_Par)
    (hε : Pw.ε = P.ε) (hε0 : 0 < P.ε) (hW0 : 0 < P.W) (hs : Work.s Pw N ^ 2 = P.lam * P.W ^ 2)
    (hη : P.eta = logScale N ^ (-(8 : ℝ)))
    (htent : ∀ i ∈ A, ∀ t h : ℝ, 0 < h → Icc (t - h) (t + h) ⊆ Icc 0 T →
      Work.s Pw N ^ 2 / Pw.ε ^ 2 * h ^ 2 ≤ logScale N ^ (-8 : ℝ) →
      Work.s Pw N ^ 2 / Pw.ε ^ 2 * (∫ u in (t - h)..(t + h), (h - |t - u|) *
        ∑ l ∈ A.erase i, Sparse.mu (‖(γ u i).1 - (γ u l).1‖ / Pw.ε)) ≤ logScale N ^ (-8 : ℝ) →
      Work.s Pw N ^ 2 / Pw.ε ^ 2 * (∫ u in (t - h)..(t + h), (h - |t - u|) *
        ∑ l ∈ (A.erase i).filter (fun l => ‖(γ u i).1 - (γ u l).1‖ < logScale N ^ (-(18 / sigmaStar)) * Pw.ε),
          Sparse.mu (‖(γ u i).1 - (γ u l).1‖ / Pw.ε)) ≤ logScale N ^ (-8 : ℝ) / 2) :
    rf_TentProp P (logScale N ^ (-(18 / sigmaStar))) A γ T := by
  intro i hi t h hh hsub hsq hmass
  have hτ0 : 0 < P.τ0 := div_pos hε0 hW0
  have hfac : Work.s Pw N ^ 2 / Pw.ε ^ 2 = P.lam / P.τ0 ^ 2 := by
    rw [hs, hε]; unfold rf_Par.τ0; field_simp
  have hsq' : Work.s Pw N ^ 2 / Pw.ε ^ 2 * (h * P.τ0) ^ 2 ≤ logScale N ^ (-8 : ℝ) := by
    rw [hfac]
    have e : P.lam / P.τ0 ^ 2 * (h * P.τ0) ^ 2 = P.lam * h ^ 2 := by field_simp
    rw [e, ← hη]; exact hsq
  have h1 := htent i hi t (h * P.τ0) (mul_pos hh hτ0) hsub hsq' (by rw [hfac, hε, ← hη]; exact hmass)
  rw [hfac, hε, ← hη] at h1
  exact h1

end ChaosF.Proofs
