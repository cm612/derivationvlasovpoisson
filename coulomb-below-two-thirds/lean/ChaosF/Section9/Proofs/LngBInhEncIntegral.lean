module

public import ChaosF.Section9.Proofs.LngBInhEncData
public import ChaosF.Section9.Proofs.LngBForce
public import ChaosF.Section3.Proofs.EncCountC

/-! # Part F, Section 9: time integrals of the encounter tests (L10204–10272) -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block Entries sc)
open S9 MeasureTheory Set Classical

private noncomputable def lngB_inh_enc_acc {N : ℕ} (D : Block N) (i : Fin N) (u : ℝ) : Pos :=
  charge N • ∑ j ∈ Finset.univ.erase i, coreForce D.ζ D.ε ((D.γ u i).1 - (D.γ u j).1)

private lemma lngB_inh_enc_acc_cont {N : ℕ} (D : Block N) {T pad : ℝ} {f : ℝ → Phase → ℝ}
    (hD : Physical D T pad f) (hN : 2 ≤ N) (i : Fin N) :
    ContinuousOn (lngB_inh_enc_acc D i) (Icc 0 D.tf) := by
  unfold lngB_inh_enc_acc
  exact (continuousOn_const : ContinuousOn (fun _ : ℝ => charge N) (Icc 0 D.tf)).smul
    (continuousOn_finsetSum (Finset.univ.erase i) fun j hj =>
    lngB_force_cont D hD hN i j (Ne.symm (Finset.ne_of_mem_erase hj)))

private lemma lngB_inh_enc_mark_deriv {N : ℕ} (D : Block N) {T pad : ℝ} {f : ℝ → Phase → ℝ}
    (hD : Physical D T pad f) (i : Fin N) (X : ℝ) {u : ℝ} (hu : u ∈ Icc 0 D.tf) :
    HasDerivWithinAt (fun v => Sparse.mark X 0 v (D.γ v i))
      ((-(u / X) • lngB_inh_enc_acc D i u, lngB_inh_enc_acc D i u) : Phase) (Icc 0 D.tf) u := by
  exact ec_mark_deriv (fun v hv => hD.system.position i (Finset.mem_univ _) v hv)
    (fun v hv => by simpa only [lngB_inh_enc_acc, add_zero] using
      hD.system.velocity i (Finset.mem_univ _) v hv) hu

lemma lngB_inh_gi_cont {N : ℕ} (D : Block N) {T pad : ℝ} {f : ℝ → Phase → ℝ}
    (hD : Physical D T pad f) (hN : 2 ≤ N) (i : Fin N) (X W : ℝ) (c : Phase) :
    ContinuousOn (ec_gi D X W c i) (Icc 0 D.tf) := by
  have hY : ContinuousOn (fun u => W⁻¹ • (Sparse.mark X 0 u (D.γ u i) - c)) (Icc 0 D.tf) :=
    fun u hu => (((lngB_inh_enc_mark_deriv D hD i X hu).sub_const c).const_smul W⁻¹).continuousWithinAt
  have hfd := (ec_theta_contDiff.continuous_fderiv (by norm_num)).comp_continuousOn hY
  have hq : ContinuousOn (fun u : ℝ => -(u / X)) (Icc 0 D.tf) := (continuousOn_id.div_const X).neg
  have ha := lngB_inh_enc_acc_cont D hD hN i
  exact hfd.clm_apply (((hq.smul ha).prodMk ha).const_smul W⁻¹)

private lemma lngB_inh_gi_integral {N : ℕ} (D : Block N) {T pad : ℝ} {f : ℝ → Phase → ℝ}
    (hD : Physical D T pad f) (hN : 2 ≤ N) (i : Fin N) (X W : ℝ) (c : Phase)
    {s t : ℝ} (hs : s ∈ Icc 0 D.tf) (ht : t ∈ Icc 0 D.tf) (hst : s ≤ t) :
    (∫ u in s..t, ec_gi D X W c i u) =
      ec_theta (W⁻¹ • (Sparse.mark X 0 t (D.γ t i) - c)) -
        ec_theta (W⁻¹ • (Sparse.mark X 0 s (D.γ s i) - c)) := by
  exact ec_integral_abs (X := fun u => (D.γ u i).1) (V := fun u => (D.γ u i).2)
    (a := lngB_inh_enc_acc D i) (fun u hu => hD.system.position i (Finset.mem_univ _) u hu)
    (fun u hu => by simpa only [lngB_inh_enc_acc, add_zero] using
      hD.system.velocity i (Finset.mem_univ _) u hu)
    (lngB_inh_enc_acc_cont D hD hN i) hs ht hst

noncomputable def lngB_inh_ga {N : ℕ} (D : Block N) (H : Entries N)
    (jj : ℕ → Fin N) (α : ℕ) (u : ℝ) : ℝ :=
  ∑ i ∈ before D H α, if entry D H i ≤ u ∧ u < H.time α then
    ec_gi D (sc xT N) (sc xr N) (Sparse.mark (sc xT N) 0 0 (D.γ 0 (jj α))) i u else 0

lemma lngB_inh_ga_int {N : ℕ} (D : Block N) (H : Entries N) {T pad : ℝ} {f : ℝ → Phase → ℝ}
    (hD : Physical D T pad f) (hN : 2 ≤ N) (jj : ℕ → Fin N) (α : ℕ) {t : ℝ}
    (ht : t ∈ Icc 0 D.tf) : IntervalIntegrable (lngB_inh_ga D H jj α) volume 0 t := by
  let F := fun i u => if entry D H i ≤ u ∧ u < H.time α then
    ec_gi D (sc xT N) (sc xr N) (Sparse.mark (sc xT N) 0 0 (D.γ 0 (jj α))) i u else 0
  have hF (i : Fin N) : IntervalIntegrable (F i) volume 0 t :=
    ec_ite_Ico ht.1 ((lngB_inh_gi_cont D hD hN i _ _ _).mono (Icc_subset_Icc_right ht.2))
  have he : lngB_inh_ga D H jj α = ∑ i ∈ before D H α, F i := by
    funext u
    rw [Finset.sum_apply u (before D H α) F]
    rfl
  rw [he]
  exact IntervalIntegrable.sum _ fun i _ => hF i

private lemma lngB_inh_enc_interval (F : ℝ → ℝ) {e a t : ℝ}
    (he : 0 ≤ e) (hea : e ≤ a) (hat : a ≤ t) :
    (∫ u in (0 : ℝ)..t, if e ≤ u ∧ u < a then F u else 0) = ∫ u in e..a, F u := by
  have heq : (fun u => if e ≤ u ∧ u < a then F u else 0) = (Ico e a).indicator F := by
    funext u
    by_cases h : e ≤ u ∧ u < a <;> simp [Set.indicator, h]
  have hsub : Ico e a ⊆ Icc 0 t := fun _ hu => ⟨he.trans hu.1, hu.2.le.trans hat⟩
  rw [heq, intervalIntegral.integral_of_le (he.trans (hea.trans hat)), ← integral_Icc_eq_integral_Ioc,
    setIntegral_indicator measurableSet_Ico, inter_eq_right.mpr hsub, integral_Ico_eq_integral_Ioo,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hea]

theorem lngB_inh_ga_one {N : ℕ} (D : Block N) (H : Entries N) {T pad : ℝ} {f : ℝ → Phase → ℝ}
    (hD : Physical D T pad f) (hN : 2 ≤ N) (hh : IsHistory D H) (jj : ℕ → Fin N)
    {α n : ℕ} (ha : α < n) {t Cs : ℝ} (hp : Prefix D H Cs n t)
    (hjj : ∀ a < H.len, ByEncounter D H a → jj a ∈ grp D (H.rep a) ∧
      (∀ i ∈ before D H a, 10 * sc xr N <
        ‖Sparse.mark (sc xT N) 0 (entry D H i) (D.γ (entry D H i) i) -
          Sparse.mark (sc xT N) 0 0 (D.γ 0 (jj a))‖) ∧
      ∃ i ∈ before D H a, ‖Sparse.mark (sc xT N) 0 (H.time a) (D.γ (H.time a) i) -
        Sparse.mark (sc xT N) 0 0 (D.γ 0 (jj a))‖ ≤ 5 * sc xr N)
    (he : ByEncounter D H α) : 1 ≤ ∫ u in (0 : ℝ)..t, lngB_inh_ga D H jj α u := by
  let X := sc xT N
  let W := sc xr N
  let c := Sparse.mark X 0 0 (D.γ 0 (jj α))
  let G := fun i u => ec_theta (W⁻¹ • (Sparse.mark X 0 u (D.γ u i) - c))
  let F := fun i u => if entry D H i ≤ u ∧ u < H.time α then ec_gi D X W c i u else 0
  have ha' : α < H.len := ha.trans_le hp.1.1
  have hT := hh.range α ha'
  have hat := hp.1.2.2.2.1 α ha
  have ht : t ∈ Icc 0 D.tf := ⟨hp.1.2.1, hp.1.2.2.1⟩
  obtain ⟨_, hzero, i₀, hi₀, hone⟩ := hjj α ha' he
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hW : 0 < W := Real.rpow_pos_of_pos hn _
  have hG₀ : G i₀ (H.time α) = 1 := by
    apply ec_theta_one
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hW.le), inv_mul_le_iff₀ hW]
    change _ ≤ W * 5
    exact hone.trans_eq (mul_comm _ _)
  have hV (i : Fin N) (hi : i ∈ before D H α) : (∫ u in (0 : ℝ)..t, F i u) = G i (H.time α) := by
    have hel := lngB_inh_enc_entry_before hh ha' hi
    have he₀ := lngA_entry_nonneg D hD.range.1 H hh.range i
    change (∫ u in (0 : ℝ)..t, if entry D H i ≤ u ∧ u < H.time α then ec_gi D X W c i u else 0) = _
    rw [lngB_inh_enc_interval _ he₀ hel hat,
      lngB_inh_gi_integral D hD hN i X W c ⟨he₀, hel.trans hT.2⟩ hT hel]
    exact sub_eq_self.mpr (ec_theta_zero_of_far hW (hzero i hi))
  change 1 ≤ ∫ u in (0 : ℝ)..t, ∑ i ∈ before D H α, F i u
  rw [intervalIntegral.integral_finsetSum (f := F) (fun i _ =>
    ec_ite_Ico ht.1 ((lngB_inh_gi_cont D hD hN i _ _ _).mono (Icc_subset_Icc_right ht.2)))]
  rw [Finset.sum_congr rfl hV]
  rw [← hG₀]
  exact Finset.single_le_sum (f := fun i => G i (H.time α))
    (fun i _ => (ec_theta_range _).1) hi₀

end ChaosF.Proofs
