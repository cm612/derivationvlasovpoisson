module

public import ChaosF.Final.Proofs.AdjPicA
public import ChaosF.Final.Proofs.AdjUni

/-! # ADJ, J4: the Picard series. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Filter Topology RepulsiveChaos RepulsiveChaos.ExampleSplit
open scoped ContDiff

/-- The terms of the Picard series. -/
noncomputable def adj_pic_d (f : ℝ → Phase → ℝ) (Φ : ℝ → ℝ → Phase → Phase) (τ : ℝ) (ψ : Phase → ℝ) :
    ℕ → ℝ → Phase → ℝ
  | 0 => fun t z => ψ (Φ τ t z)
  | n + 1 => fun t z =>
      -(∫ u in t..τ, adj_kernelConvolution (adj_testCurrent f (adj_pic_d f Φ τ ψ n) u) (Φ u t z).1)

theorem adj_pic_G_eq (f φ : ℝ → Phase → ℝ) (u : ℝ) (x : Pos) :
    adj_uni_G f u (φ u) x = adj_kernelConvolution (adj_testCurrent f φ u) x := rfl

/-- **J4**: the Picard solution. -/
theorem adj_picard {T pad : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase} (hT : 0 < T) (hpad : 0 < pad)
    (hD : adj_Data T pad f) (h1 : adj_J1Stmt T pad Φ) (h2 : adj_J2Stmt T pad f) (h3 : adj_J3Stmt T pad Φ) :
    adj_J4Stmt T pad f Φ := by
  obtain ⟨C₀, hC₀, hi, hii, _⟩ := h2
  obtain ⟨C₁', h3⟩ := h3
  intro τ hτ ψ ⟨hψ, Kψ, hKψ⟩
  set C₁ : ℝ := max C₁' 0 with hC₁d
  have hC₁ : 0 ≤ C₁ := le_max_right _ _
  have hτI : τ ∈ adj_I T pad := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  set L : ℝ := T + pad with hL
  have hL0 : 0 ≤ L := by linarith
  have hlen : ∀ t ∈ adj_I T pad, |t - τ| ≤ L := by
    intro t ht
    have a : t ∈ Icc (-(pad / 2)) (T + pad / 2) := ht
    have b : τ ∈ Icc (-(pad / 2)) (T + pad / 2) := hτI
    rw [abs_le]
    constructor <;> linarith [a.1, a.2, b.1, b.2]
  -- the flow bounds
  obtain ⟨_, ⟨Kf, hKf⟩, _, _⟩ := jet_to_contDiff 4 h1
  set D : ℝ := max 1 Kf with hDdef
  have hD1 : 1 ≤ D := le_max_left _ _
  set Kψ' : ℝ := max Kψ 0 with hKψ'
  have hKψ0 : 0 ≤ Kψ' := le_max_right _ _
  have hKψb : ∀ j ≤ 4, ∀ z, ‖iteratedFDeriv ℝ j ψ z‖ ≤ Kψ' := fun j hj z =>
    (hKψ z j hj).trans (le_max_left _ _)
  set M : ℝ := 24 * Kψ' * D ^ 4 with hM
  have hM0 : 0 ≤ M := by positivity
  set d := adj_pic_d f Φ τ ψ with hd
  set a : ℕ → ℝ → ℝ := fun n t => M * (C₀ * C₁) ^ n * |t - τ| ^ n / n.factorial with ha
  have ha0 : ∀ n t, 0 ≤ a n t := fun n t => by positivity
  have hXj : JetH unitW 0 4 Phase (fun (t : ↥(adj_I T pad)) (z : Phase) => Φ τ (t : ℝ) z) :=
    jet_reindex 4 h1 (show Continuous (fun t : ↥(adj_I T pad) => ((⟨τ, hτI⟩ : ↥(adj_I T pad)), t)) from
      continuous_const.prodMk continuous_id)
  have hind : ∀ n, JetH unitW 0 4 ℝ (fun (t : ↥(adj_I T pad)) (z : Phase) => d n (t : ℝ) z) ∧
      ∀ t ∈ adj_I T pad, ∀ j ≤ 4, ∀ z, ‖iteratedFDeriv ℝ j (d n t) z‖ ≤ a n t := by
    intro n
    induction n with
    | zero =>
      have hψj : JetH unitW 0 4 ℝ (fun _ : Unit => ψ) := adj_pic_jet_const 4 hψ hKψb
      have hψb : ∃ C : ℝ, ∀ (_ : Unit) (y : Phase), ‖ψ y‖ ≤ C :=
        ⟨Kψ', fun _ y => by simpa only [norm_iteratedFDeriv_zero] using hKψb 0 (by omega) y⟩
      have hXc : Continuous (fun p : ↥(adj_I T pad) × Phase => Φ τ (p.1 : ℝ) p.2) := adj_pic_jet_cont hXj
      refine ⟨adj_int_comp (V' := Phase) 4 hψj hψb (k := fun _ : ↥(adj_I T pad) => ()) continuous_const
        (φ := fun (t : ↥(adj_I T pad)) (z : Phase) => Φ τ (t : ℝ) z) hXc (fun _ => hXj), ?_⟩
      intro t ht j hj z
      have hXd : ContDiff ℝ 4 (Φ τ t) := (jet_to_contDiff 4 hXj).1 ⟨t, ht⟩
      have hXD : ∀ i, 1 ≤ i → i ≤ j → ‖iteratedFDeriv ℝ i (Φ τ t) z‖ ≤ D ^ i := by
        intro i hi1 hij
        have h := hKf (⟨τ, hτI⟩, ⟨t, ht⟩) z i hi1 (by omega)
        simp only [unitW, mul_one] at h
        exact h.trans ((le_max_right 1 Kf).trans (le_self_pow₀ hD1 (by omega)))
      have hc := norm_iteratedFDeriv_comp_le hψ hXd (n := j) (by exact_mod_cast hj) z
        (C := Kψ') (D := D) (fun i hi1 => hKψb i (by omega) _) hXD
      have hfac : (j.factorial : ℝ) ≤ 24 := by
        have : j.factorial ≤ 24 := (Nat.factorial_le hj).trans (by decide)
        exact_mod_cast this
      have hDj : D ^ j ≤ D ^ 4 := pow_le_pow_right₀ hD1 hj
      have e : a 0 t = M := by simp [ha]
      rw [e, hM]
      exact hc.trans (mul_le_mul (mul_le_mul_of_nonneg_right hfac hKψ0) hDj (by positivity) (by positivity))
    | succ n ih =>
      obtain ⟨hj, hb⟩ := ih
      have hbd : ∃ B : ℝ, ∀ u ∈ adj_I T pad, ∀ z : Phase, |d n u z| ≤ B := by
        refine ⟨M * (C₀ * C₁) ^ n * L ^ n / n.factorial, fun u hu z => ?_⟩
        have h := hb u hu 0 (by omega) z
        rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
        refine h.trans ?_
        simp only [ha]
        have := pow_le_pow_left₀ (abs_nonneg _) (hlen u hu) n
        gcongr
      have hG := hii (d n) hbd hj
      set g : ℝ → Pos → ℝ := fun u x => adj_kernelConvolution (adj_testCurrent f (d n) u) x with hg
      set m : ℝ → ℝ := fun u => C₀ * a n u with hm
      have hmc : ContinuousOn m (adj_I T pad) :=
        (show Continuous m by simp only [hm, ha]; fun_prop).continuousOn
      have hm0 : ∀ u ∈ adj_I T pad, 0 ≤ m u := fun u _ => mul_nonneg hC₀ (ha0 n u)
      have hgm : ∀ u ∈ adj_I T pad, ∀ j ≤ 4, ∀ x : Pos, ‖iteratedFDeriv ℝ j (g u) x‖ ≤ m u := by
        intro u hu j hjj x
        exact (hi u hu (d n u) (a n u) ((jet_to_contDiff 4 hj).1 ⟨u, hu⟩) (hb u hu)).2 j hjj x
      obtain ⟨hI, hIb⟩ := h3 g m hmc hm0 hG hgm τ hτI
      have hneg : (fun (t : ↥(adj_I T pad)) (z : Phase) => d (n + 1) (t : ℝ) z) =
          fun (t : ↥(adj_I T pad)) (z : Phase) => (-ContinuousLinearMap.id ℝ ℝ)
            (∫ u in (t : ℝ)..τ, g u (Φ u t z).1) := rfl
      refine ⟨hneg ▸ jet_postcomp 4 (-ContinuousLinearMap.id ℝ ℝ) hI, fun t ht j hjj z => ?_⟩
      have e : d (n + 1) t = -(fun z : Phase => ∫ u in t..τ, g u (Φ u t z).1) := rfl
      rw [e, iteratedFDeriv_neg_apply, norm_neg]
      refine (hIb t ht z j hjj).trans ?_
      refine (mul_le_mul_of_nonneg_right (le_max_left C₁' 0) (abs_nonneg _)).trans_eq ?_
      rw [← hC₁d]
      have e2 : m = fun u => (C₀ * M * (C₀ * C₁) ^ n / n.factorial) * |u - τ| ^ n := by
        funext u
        simp only [hm, ha]
        ring
      have hc : 0 ≤ C₀ * M * (C₀ * C₁) ^ n / n.factorial := by positivity
      rw [e2, intervalIntegral.integral_const_mul, abs_mul, abs_of_nonneg hc, adj_uni_int_pow]
      simp only [ha, Nat.factorial_succ]
      push_cast
      have hf : (n.factorial : ℝ) ≠ 0 := by positivity
      have hn : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp
      ring
  -- summation
  set b : ℕ → ℝ := fun n => M * (C₀ * C₁) ^ n * L ^ n / n.factorial with hbdef
  have hbs : Summable b := by
    refine ((Real.summable_pow_div_factorial (C₀ * C₁ * L)).mul_left M).congr fun n => ?_
    simp only [hbdef, mul_pow]
    ring
  have hab : ∀ n, ∀ t ∈ adj_I T pad, a n t ≤ b n := by
    intro n t ht
    have := pow_le_pow_left₀ (abs_nonneg _) (hlen t ht) n
    simp only [ha, hbdef]
    gcongr
  have hdb : ∀ n, ∀ t ∈ adj_I T pad, ∀ j ≤ 4, ∀ z, ‖iteratedFDeriv ℝ j (d n t) z‖ ≤ b n :=
    fun n t ht j hj z => ((hind n).2 t ht j hj z).trans (hab n t ht)
  have hd0 : ∀ n, ∀ t ∈ adj_I T pad, ∀ z, ‖d n t z‖ ≤ b n := fun n t ht z => by
    simpa only [norm_iteratedFDeriv_zero] using hdb n t ht 0 (by omega) z
  set φ : ℝ → Phase → ℝ := fun t z => ∑' n, d n t z with hφ
  obtain ⟨hjet, _⟩ := adj_pic_series (ι := ↥(adj_I T pad)) (V := Phase) hbs 4 (W := ℝ)
    (g := fun n (t : ↥(adj_I T pad)) (z : Phase) => d n (t : ℝ) z) (fun n => (hind n).1)
    (fun n t j hj z => hdb n t t.2 j hj z)
  have hφB : ∀ t ∈ adj_I T pad, ∀ z : Phase, |φ t z| ≤ ∑' n, b n := fun t ht z => by
    rw [← Real.norm_eq_abs]
    exact tsum_of_norm_bounded hbs.hasSum fun n => hd0 n t ht z
  refine ⟨φ, fun t ht z => ?_, ⟨∑' n, b n, hφB⟩, hjet⟩
  -- the operator of the series
  have hG : ∀ u ∈ adj_I T pad, ∀ x : Pos,
      HasSum (fun n => adj_uni_G f u (d n u) x) (adj_uni_G f u (φ u) x) := by
    intro u hu x
    have hC4 : ∀ n, ContDiff ℝ 4 (d n u) := fun n => (jet_to_contDiff 4 (hind n).1).1 ⟨u, hu⟩
    have hGb : ∀ n, ‖adj_uni_G f u (d n u) x‖ ≤ C₀ * b n := fun n => by
      have := (hi u hu (d n u) (b n) (hC4 n) (hdb n u hu)).2 0 (by omega) x
      rwa [norm_iteratedFDeriv_zero] at this
    have hsum : Summable (fun n => adj_uni_G f u (d n u) x) :=
      Summable.of_norm_bounded (hbs.mul_left C₀) hGb
    -- the tails
    have htail : ∀ N, ContDiff ℝ 4 (fun z => ∑' k, d (k + N) u z) ∧
        ∀ j ≤ 4, ∀ z, ‖iteratedFDeriv ℝ j (fun z => ∑' k, d (k + N) u z) z‖ ≤ ∑' k, b (k + N) := by
      intro N
      obtain ⟨hj, hjb⟩ := adj_pic_series (ι := Unit) (V := Phase)
        ((summable_nat_add_iff N).2 hbs) 4 (W := ℝ)
        (g := fun k (_ : Unit) (z : Phase) => d (k + N) u z)
        (fun k => adj_pic_jet_const 4 (hC4 (k + N)) (hdb (k + N) u hu))
        (fun k _ j hj z => hdb (k + N) u hu j hj z)
      exact ⟨(jet_to_contDiff 4 hj).1 (), fun j hjj z => hjb () j hjj z⟩
    have hfd : ∀ (h : Phase → ℝ) (B : ℝ), (∀ j ≤ 4, ∀ z, ‖iteratedFDeriv ℝ j h z‖ ≤ B) →
        ∀ z, ‖fderiv ℝ h z‖ ≤ B := by
      intro h B hh z
      have := hh 1 (by omega) z
      rwa [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_zero] at this
    have hsplit : ∀ N z, (∑' k, d (k + N) u z) = d N u z + ∑' k, d (k + (N + 1)) u z := by
      intro N z
      have hs : Summable (fun k => d (k + N) u z) :=
        (summable_nat_add_iff N).2 (Summable.of_norm_bounded hbs fun n => hd0 n u hu z)
      rw [hs.tsum_eq_zero_add]
      simp only [zero_add, add_assoc, add_comm 1 N]
    have hrec : ∀ N, adj_uni_G f u (fun z => ∑' k, d (k + N) u z) x =
        adj_uni_G f u (φ u) x - ∑ k ∈ Finset.range N, adj_uni_G f u (d k u) x := by
      intro N
      induction N with
      | zero => simp [hφ]
      | succ N ih =>
        have e : (fun z => ∑' k, d (k + (N + 1)) u z) =
            fun z => (∑' k, d (k + N) u z) - d N u z := by
          funext z
          rw [hsplit N z]
          ring
        rw [e, adj_uni_G_sub hpad hD hu ((htail N).1.of_le (by norm_num)) ((hC4 N).of_le (by norm_num))
          (hfd _ _ (htail N).2) (hfd _ _ (hdb N u hu)) x, ih, Finset.sum_range_succ]
        ring
    have hlim : Tendsto (fun N => ∑ k ∈ Finset.range N, adj_uni_G f u (d k u) x) atTop
        (𝓝 (adj_uni_G f u (φ u) x)) := by
      have h0 : Tendsto (fun N => adj_uni_G f u (fun z => ∑' k, d (k + N) u z) x) atTop (𝓝 0) := by
        have hz : Tendsto (fun N => C₀ * ∑' k, b (k + N)) atTop (𝓝 0) := by
          simpa using (tendsto_sum_nat_add b).const_mul C₀
        refine squeeze_zero_norm (fun N => ?_) hz
        have := (hi u hu _ _ (htail N).1 (htail N).2).2 0 (by omega) x
        rwa [norm_iteratedFDeriv_zero] at this
      have h := h0.const_sub (adj_uni_G f u (φ u) x)
      rw [sub_zero] at h
      refine h.congr fun N => ?_
      rw [hrec]
      ring
    have := tendsto_nhds_unique hsum.hasSum.tendsto_sum_nat hlim
    exact this ▸ hsum.hasSum
  -- integrate
  have hIcc : uIoc t τ ⊆ adj_I T pad :=
    uIoc_subset_uIcc.trans ((convex_Icc (-(pad / 2)) (T + pad / 2)).ordConnected.uIcc_subset ht hτI)
  set F : ℕ → ℝ → ℝ := fun n u => adj_kernelConvolution (adj_testCurrent f (d n) u) (Φ u t z).1 with hF
  have hmeas : ∀ n, AEStronglyMeasurable (F n) (volume.restrict (uIoc t τ)) := by
    intro n
    have hbd : ∃ B : ℝ, ∀ u ∈ adj_I T pad, ∀ z : Phase, |d n u z| ≤ B :=
      ⟨b n, fun u hu z => by simpa [Real.norm_eq_abs] using hd0 n u hu z⟩
    have hG' : Continuous (fun p : ↥(adj_I T pad) × Pos =>
        adj_kernelConvolution (adj_testCurrent f (d n) (p.1 : ℝ)) p.2) :=
      adj_pic_jet_cont (hii (d n) hbd (hind n).1)
    have hXc : Continuous (fun u : ↥(adj_I T pad) => (Φ u t z).1) := by
      have h' : Continuous (fun p : (↥(adj_I T pad) × ↥(adj_I T pad)) × Phase => Φ p.1.1 p.1.2 p.2) :=
        adj_pic_jet_cont h1
      exact continuous_fst.comp (h'.comp
        ((continuous_id.prodMk (continuous_const (y := (⟨t, ht⟩ : ↥(adj_I T pad))))).prodMk
          (continuous_const (y := z))))
    have hc : ContinuousOn (F n) (adj_I T pad) :=
      adj_pic_contOn (G := fun u x => adj_kernelConvolution (adj_testCurrent f (d n) u) x)
        (X := fun u => (Φ u t z).1) hG' hXc
    exact (hc.mono hIcc).aestronglyMeasurable measurableSet_uIoc
  have hsumI : HasSum (fun n => ∫ u in t..τ, F n u)
      (∫ u in t..τ, adj_kernelConvolution (adj_testCurrent f φ u) (Φ u t z).1) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence (fun n _ => C₀ * b n) hmeas
      (fun n => ae_of_all _ fun u hu => ?_) (ae_of_all _ fun u _ => hbs.mul_left C₀)
      intervalIntegrable_const (ae_of_all _ fun u hu => ?_)
    swap
    · have h := hG u (hIcc hu) (Φ u t z).1
      simp only [fun n u x => adj_pic_G_eq f (d n) u x, adj_pic_G_eq f φ] at h
      exact h
    simp only [hF]
    have := (hi u (hIcc hu) (d n u) (b n) ((jet_to_contDiff 4 (hind n).1).1 ⟨u, hIcc hu⟩)
      (hdb n u (hIcc hu))).2 0 (by omega) (Φ u t z).1
    rwa [norm_iteratedFDeriv_zero] at this
  have hs : Summable (fun n => d n t z) := Summable.of_norm_bounded hbs fun n => hd0 n t ht z
  have hsn : HasSum (fun n => d (n + 1) t z)
      (-(∫ u in t..τ, adj_kernelConvolution (adj_testCurrent f φ u) (Φ u t z).1)) :=
    hsumI.neg
  have h0 : d 0 t z = ψ (Φ τ t z) := rfl
  have e : φ t z = ∑' n, d n t z := rfl
  rw [e, hs.tsum_eq_zero_add, hsn.tsum_eq, h0, ← sub_eq_add_neg]

end ChaosF.Proofs
