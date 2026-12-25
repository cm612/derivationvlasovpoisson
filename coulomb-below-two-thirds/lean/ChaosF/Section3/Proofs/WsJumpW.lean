module

public import ChaosF.Section3.Proofs.WsJump5
public import ChaosF.Section3.Proofs.CpPC

/-! # Part F, `sel:signed`: the signed work changes by `O(δ)` under the interpolation (prefix `ws_`) -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF ChaosF.Work RepulsiveChaos MeasureTheory Set Finset Filter Topology
open Classical

variable {n : ℕ} [ProfileFamily]

/-- The integrand of the signed work for a kernel `X`, pair `(i, l)`, at time `s`. -/
noncomputable def ws_phi (p : StressParams) (a : StressPaths n) (X : Fin n → ℝ → ws_Op) (i l : Fin n)
    (s : ℝ) : ℝ :=
  dimForce p (relR a s i l) * stressPsi (relV a s i l) * inner ℝ (relN a s i l) (X l s (relV a s i l))

theorem ws_M_cp {p : StressParams} {a : StressPaths n} {Cs : ℝ} {J : Finset ℝ}
    {M M' : Fin n → ℝ → ws_Op} {Q : Fin n → ℝ → ℝ} (hPK : ws_PKer p a Cs J M M' Q) (j : Fin n) :
    cp_PC p.T (fun t => M j t) :=
  ⟨J, fun x y hx hxy hy hd => by
    obtain ⟨K, K', hder, -, heq⟩ := hPK.piece x y hx hxy hy hd j
    exact ⟨K, fun t ht => (hder t ht).continuousWithinAt, fun s hs => (heq hs).symm⟩⟩

theorem ws_phi_cp {p : StressParams} {a : StressPaths n} {X : Fin n → ℝ → ws_Op} (hd : StressData p a)
    (hX : ∀ l, cp_PC p.T (fun t => X l t)) (i l : Fin n) (hil : i ≠ l) :
    cp_PC p.T (ws_phi p a X i l) := by
  obtain ⟨hF, -, hV, -⟩ := StressRest.budget_pair_cont p a hd i l hil
  have hX' : ContinuousOn (fun t => relX a t i l) (Icc 0 p.T) :=
    (hd.continuous_x i).sub (hd.continuous_x l)
  have hR : ContinuousOn (fun t => relR a t i l) (Icc 0 p.T) := hX'.norm
  have hN : ContinuousOn (fun t => relN a t i l) (Icc 0 p.T) :=
    (hR.inv₀ (fun t ht => (hd.distinct t ht i l hil).ne')).smul hX'
  have c1 := cp_PC_of_continuousOn hF
  have c2 := cp_PC_of_continuousOn (stressPsi_continuous.comp_continuousOn hV)
  have c3 : cp_PC p.T (fun t => inner ℝ (relN a t i l) (X l t (relV a t i l))) :=
    cp_PC_comp (Φ := fun q : Pos × Pos => inner ℝ q.1 q.2) continuous_inner
      (cp_PC_pair (cp_PC_of_continuousOn hN) (cp_PC_clm_apply (hX l) (cp_PC_of_continuousOn hV)))
  exact cp_PC_mul (cp_PC_mul c1 c2) c3

theorem ws_phi_int {p : StressParams} {a : StressPaths n} {X : Fin n → ℝ → ws_Op} (hd : StressData p a)
    (hX : ∀ l, cp_PC p.T (fun t => X l t)) (hT : 0 < p.T) (i l : Fin n) (hil : i < l) :
    IntegrableOn (ws_phi p a X i l) (Icc 0 p.T) :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mp
    (cp_PC.intervalIntegrable_of (ws_phi_cp hd hX i l hil.ne) le_rfl hT.le le_rfl)

/-- The pair weights are bounded on `[0, T]`. -/
theorem ws_G_bound {p : StressParams} {a : StressPaths n} (hd : StressData p a) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ i l : Fin n, i ≠ l → ∀ t ∈ Icc 0 p.T,
      ‖dimForce p (relR a t i l)‖ * ‖relV a t i l‖ ≤ G := by
  have hex : ∀ i l : Fin n, ∃ g : ℝ, i ≠ l → ∀ t ∈ Icc 0 p.T,
      ‖dimForce p (relR a t i l)‖ * ‖relV a t i l‖ ≤ g := by
    intro i l
    by_cases hil : i ≠ l
    · obtain ⟨hF, -, hV, -⟩ := StressRest.budget_pair_cont p a hd i l hil
      obtain ⟨g, hg⟩ := isCompact_Icc.exists_bound_of_continuousOn (hF.norm.mul hV.norm)
      refine ⟨g, fun _ t ht => ?_⟩
      simpa [Pi.mul_apply, norm_mul, norm_norm] using hg t ht
    · exact ⟨0, fun h => absurd h hil⟩
  choose gf hgf using hex
  obtain ⟨G, hG⟩ := Finset.exists_le (insert 0
    ((Finset.univ : Finset (Fin n × Fin n)).image (fun q => gf q.1 q.2)))
  refine ⟨G, hG 0 (Finset.mem_insert_self _ _), fun i l hil t ht => ?_⟩
  exact (hgf i l hil t ht).trans (hG _ (Finset.mem_insert_of_mem
    (Finset.mem_image.mpr ⟨(i, l), Finset.mem_univ _, rfl⟩)))

/-- Off the ramps the two kernels agree at the point. -/
theorem ws_M_eq_RS {p : StressParams} {a : StressPaths n} {Cs : ℝ} {J : Finset ℝ}
    {M M' : Fin n → ℝ → ws_Op} {Q : Fin n → ℝ → ℝ} (hPK : ws_PKer p a Cs J M M' Q)
    {K K' : ℝ → ℝ → Fin n → ℝ → ws_Op} (hK : ws_PiecesOf p.T J M K K') {δ : ℝ}
    (j : Fin n) {t : ℝ} (ht : t ∈ Ioo 0 p.T) (htn : t ∉ ws_nodes p.T J)
    (hrf : ∀ τ ∈ J, t ∉ Ico τ (τ + δ)) : ws_RS p.T J K δ j t = M j t := by
  rw [ws_RS_off (p := p) j hrf]
  obtain ⟨-, hL0, -, hLlt, hLd, -, -, hRT, hRgt, hRd⟩ :=
    ws_gap_props hPK.jumps (t := t) ⟨ht.1.le, ht.2.le⟩
  have hlt : ws_gapL p.T J t < ws_gapR p.T J t := lt_trans (hLlt ht.1) (hRgt ht.2)
  have hdis : Disjoint (Ioo (ws_gapL p.T J t) (ws_gapR p.T J t)) (J : Set ℝ) := by
    rw [Set.disjoint_left]
    intro s hs hsJ
    have htJ : t ∉ J := fun h => htn (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    rcases lt_trichotomy s t with h | h | h
    · exact Set.disjoint_left.mp hLd ⟨hs.1, h⟩ hsJ
    · exact htJ (by rw [← h]; exact Finset.mem_coe.mp hsJ)
    · exact Set.disjoint_left.mp hRd ⟨h, hs.2⟩ hsJ
  exact (hK _ _ hL0 hlt hRT hdis j).2.2 ⟨hLlt ht.1, hRgt ht.2⟩

/-- The pointwise comparison of the two integrands of the signed work. -/
theorem ws_phi_close {p : StressParams} {a : StressPaths n} {Cs : ℝ} {J : Finset ℝ}
    {M M' : Fin n → ℝ → ws_Op} {Q : Fin n → ℝ → ℝ} (hd : StressData p a) (hPK : ws_PKer p a Cs J M M' Q)
    {X : Fin n → ℝ → ws_Op} (hXb : ∀ l t, t ∈ Ioo 0 p.T → t ∉ J → ‖M l t - X l t‖ ≤ 2 * Cs)
    {G : ℝ} (hG : ∀ i l : Fin n, i ≠ l → ∀ t ∈ Icc 0 p.T, ‖dimForce p (relR a t i l)‖ * ‖relV a t i l‖ ≤ G)
    (i l : Fin n) (hil : i ≠ l) {t : ℝ} (ht : t ∈ Icc 0 p.T) (htJ : t ∉ J) (ht' : t ∈ Ioo 0 p.T) :
    ‖ws_phi p a M i l t - ws_phi p a X i l t‖ ≤ 2 * Cs * G := by
  have hw := hG i l hil t ht
  set w := relV a t i l
  set N := relN a t i l
  set x := (M l t - X l t) w with hx
  have e : ws_phi p a M i l t - ws_phi p a X i l t =
      dimForce p (relR a t i l) * stressPsi (relV a t i l) * inner ℝ N x := by
    have hsub : (M l t - X l t) w = M l t w - X l t w := rfl
    simp only [ws_phi, hx, hsub, inner_sub_right]
    ring
  rw [e]
  have hpsi0 := stressPsi_nonneg (relV a t i l)
  have hpsi1 := (stressPsi_bounds' (relV a t i l)).2
  have hN1 := norm_relN_le_one a t i l
  have hin : ‖inner ℝ N x‖ ≤ ‖x‖ := (norm_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hN1)
  have hxb : ‖x‖ ≤ 2 * Cs * ‖w‖ :=
    ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hXb l t ht' htJ) (norm_nonneg _)))
  rw [norm_mul, norm_mul, Real.norm_of_nonneg hpsi0]
  have hdF := norm_nonneg (dimForce p (relR a t i l))
  have hCs : 0 ≤ Cs := hPK.nonneg
  calc ‖dimForce p (relR a t i l)‖ * stressPsi (relV a t i l) * ‖inner ℝ N x‖
      ≤ ‖dimForce p (relR a t i l)‖ * 1 * ‖x‖ := by
        gcongr
    _ ≤ ‖dimForce p (relR a t i l)‖ * 1 * (2 * Cs * ‖w‖) := by gcongr
    _ = 2 * Cs * (‖dimForce p (relR a t i l)‖ * ‖w‖) := by ring
    _ ≤ 2 * Cs * G := by gcongr

/-- The signed work integrand, as a function of time, summed over the pairs. -/
noncomputable def ws_ind_sum (p : StressParams) (a : StressPaths n) (m : ℝ → Finset (Fin n))
    (X : Fin n → ℝ → ws_Op) (t : ℝ) : ℝ :=
  ∑ i : Fin n, ∑ l : Fin n,
    {s : ℝ | s ∈ Icc 0 p.T ∧ i ∈ m s ∧ l ∈ m s ∧ i < l}.indicator (fun s => ws_phi p a X i l s) t

/-- The pointwise comparison for one pair, away from the nodes. -/
theorem ws_pair_pt {p : StressParams} {a : StressPaths n} {Cs : ℝ} {J : Finset ℝ}
    {M M' : Fin n → ℝ → ws_Op} {Q : Fin n → ℝ → ℝ} (hd : StressData p a) (hPK : ws_PKer p a Cs J M M' Q)
    {K K' : ℝ → ℝ → Fin n → ℝ → ws_Op} (hK : ws_PiecesOf p.T J M K K') {δ : ℝ} (hδ : 0 < δ)
    (hT : 0 < p.T) (hsm : ws_small p.T J δ) (m : ℝ → Finset (Fin n)) {G : ℝ} (hG0 : 0 ≤ G)
    (hG : ∀ i l : Fin n, i ≠ l → ∀ t ∈ Icc 0 p.T, ‖dimForce p (relR a t i l)‖ * ‖relV a t i l‖ ≤ G)
    (hXb : ∀ l t, t ∈ Ioo 0 p.T → t ∉ J → ‖M l t - ws_RS p.T J K δ l t‖ ≤ 2 * Cs)
    (i l : Fin n) {t : ℝ} (ht : t ∈ Ioo 0 p.T) (htn : t ∉ ws_nodes p.T J) (htJ : t ∉ J)
    {v : ℝ} (hv0 : 0 ≤ v) (hv1 : (∃ τ ∈ J, t ∈ Ioo τ (τ + δ)) → 1 ≤ v) :
    ‖{s : ℝ | s ∈ Icc 0 p.T ∧ i ∈ m s ∧ l ∈ m s ∧ i < l}.indicator (fun s => ws_phi p a M i l s) t
      - {s : ℝ | s ∈ Icc 0 p.T ∧ i ∈ m s ∧ l ∈ m s ∧ i < l}.indicator
          (fun s => ws_phi p a (ws_RS p.T J K δ) i l s) t‖ ≤ 2 * Cs * G * v := by
  have hCs : 0 ≤ Cs := hPK.nonneg
  have h2 : 0 ≤ 2 * Cs * G := mul_nonneg (mul_nonneg zero_le_two hCs) hG0
  by_cases hS : i ∈ m t ∧ l ∈ m t ∧ i < l
  · have hmem : t ∈ {s : ℝ | s ∈ Icc 0 p.T ∧ i ∈ m s ∧ l ∈ m s ∧ i < l} :=
      ⟨Ioo_subset_Icc_self ht, hS.1, hS.2.1, hS.2.2⟩
    rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem]
    by_cases hr : ∃ τ ∈ J, t ∈ Ioo τ (τ + δ)
    · have hc := ws_phi_close hd hPK hXb hG i l hS.2.2.ne (Ioo_subset_Icc_self ht) htJ ht
      exact hc.trans (le_mul_of_one_le_right h2 (hv1 hr))
    · have hrf : ∀ τ ∈ J, t ∉ Ico τ (τ + δ) := fun τ hτ hI =>
        hr ⟨τ, hτ, lt_of_le_of_ne hI.1 (fun e => htJ (e ▸ hτ)), hI.2⟩
      have e : ws_RS p.T J K δ l t = M l t := ws_M_eq_RS hPK hK l ht htn hrf
      have hφ : ws_phi p a M i l t = ws_phi p a (ws_RS p.T J K δ) i l t := by
        simp only [ws_phi, e]
      rw [hφ, sub_self, norm_zero]
      exact mul_nonneg h2 hv0
  · have hn : t ∉ {s : ℝ | s ∈ Icc 0 p.T ∧ i ∈ m s ∧ l ∈ m s ∧ i < l} :=
      fun h => hS ⟨h.2.1, h.2.2.1, h.2.2.2⟩
    rw [Set.indicator_of_notMem hn, Set.indicator_of_notMem hn, sub_self, norm_zero]
    exact mul_nonneg h2 hv0

/-- The signed work changes by `O(δ)` when the kernel is replaced by its interpolation. -/
theorem ws_work_close {p : StressParams} {a : StressPaths n} {Cs : ℝ} {J : Finset ℝ}
    {M M' : Fin n → ℝ → ws_Op} {Q : Fin n → ℝ → ℝ} (hd : StressData p a) (hPK : ws_PKer p a Cs J M M' Q)
    {K K' : ℝ → ℝ → Fin n → ℝ → ws_Op} (hK : ws_PiecesOf p.T J M K K') (m : ℝ → Finset (Fin n))
    (hm : GrowingList p m) (hT : 0 < p.T) :
    ∃ B : ℝ, ∀ᶠ δ in 𝓝[>] (0 : ℝ), |ws_work p a m M - ws_work p a m (ws_RS p.T J K δ)| ≤ δ * B := by
  obtain ⟨G, hG0, hG⟩ := ws_G_bound hd
  have hCs : 0 ≤ Cs := hPK.nonneg
  have hJ : ∀ τ ∈ J, τ ∈ Ioo 0 p.T := hPK.jumps
  obtain ⟨δ0, hδ0, hsm0⟩ := ws_small_exists hJ
  refine ⟨(n : ℝ) * n * (2 * Cs * G) * (J.card : ℝ), ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hδ0] with δ hδ
  have hδp : 0 < δ := hδ.1
  have hsm : ws_small p.T J δ := hsm0 δ hδp hδ.2
  have hMc : ∀ l, cp_PC p.T (fun t => M l t) := fun l => ws_M_cp hPK l
  have hRSc : ∀ l, cp_PC p.T (fun t => ws_RS p.T J K δ l t) := fun l =>
    cp_PC_of_continuousOn (ws_RS_cont hPK hK hδp hsm hT l)
  have hXb : ∀ l t, t ∈ Ioo 0 p.T → t ∉ J → ‖M l t - ws_RS p.T J K δ l t‖ ≤ 2 * Cs := by
    intro l t ht htJ
    have h1 := hPK.bound l t ht htJ
    have h2 := ws_RS_bound hPK hK hδp hT hsm l t (Ioo_subset_Icc_self ht)
    calc ‖M l t - ws_RS p.T J K δ l t‖ ≤ ‖M l t‖ + ‖ws_RS p.T J K δ l t‖ := norm_sub_le _ _
      _ ≤ 2 * Cs := by linarith
  have hrep : ∀ X : Fin n → ℝ → ws_Op,
      ws_work p a m X = ∫ t in Icc 0 p.T, ws_ind_sum p a m X t := by
    intro X
    unfold ws_work
    refine setIntegral_congr_fun measurableSet_Icc (fun t ht => ?_)
    exact ws_pair_sum_eq (m := m) (fun i l s => ws_phi p a X i l s) ht
  have hint : ∀ X : Fin n → ℝ → ws_Op, (∀ l, cp_PC p.T (fun t => X l t)) →
      IntegrableOn (fun t => ws_ind_sum p a m X t) (Icc 0 p.T) := by
    intro X hX
    refine integrable_finsetSum Finset.univ (fun i _ => integrable_finsetSum Finset.univ
      (fun l _ => ?_))
    by_cases hil : i < l
    · exact (ws_phi_int hd hX hT i l hil).indicator (ws_pair_meas hm i l)
    · have he : {s : ℝ | s ∈ Icc 0 p.T ∧ i ∈ m s ∧ l ∈ m s ∧ i < l} = ∅ := by
        ext s
        simp only [mem_setOf_eq, mem_empty_iff_false, iff_false]
        rintro ⟨-, -, -, h⟩
        exact hil h
      rw [he, Set.indicator_empty]
      exact integrableOn_zero
  have hae : ∀ᵐ t ∂(volume.restrict (Icc 0 p.T)), t ∉ (ws_nodes p.T J : Set ℝ) :=
    ae_restrict_of_ae ((ws_nodes p.T J).countable_toSet.ae_notMem volume)
  have hbound : ∀ᵐ t ∂(volume.restrict (Icc 0 p.T)),
      ‖ws_ind_sum p a m M t - ws_ind_sum p a m (ws_RS p.T J K δ) t‖ ≤
        (n : ℝ) * n * (2 * Cs * G) *
          ∑ τ ∈ J, (Ioo τ (τ + δ)).indicator (fun _ => (1 : ℝ)) t := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hae] with t ht htN
    have ht' : t ∈ Ioo 0 p.T :=
      ⟨lt_of_le_of_ne ht.1 (fun e => htN (by subst e; simp [ws_nodes])),
        lt_of_le_of_ne ht.2 (fun e => htN (by subst e; simp [ws_nodes]))⟩
    have htJ : t ∉ J := fun h => htN (by simp [ws_nodes, h])
    have hv0 : 0 ≤ ∑ τ ∈ J, (Ioo τ (τ + δ)).indicator (fun _ => (1 : ℝ)) t :=
      Finset.sum_nonneg fun τ _ => Set.indicator_nonneg (fun _ _ => zero_le_one) t
    have hv1 : (∃ τ ∈ J, t ∈ Ioo τ (τ + δ)) →
        1 ≤ ∑ τ ∈ J, (Ioo τ (τ + δ)).indicator (fun _ => (1 : ℝ)) t := by
      rintro ⟨τ, hτ, hτt⟩
      have := Finset.single_le_sum (f := fun τ => (Ioo τ (τ + δ)).indicator (fun _ => (1 : ℝ)) t)
        (fun τ _ => Set.indicator_nonneg (fun _ _ => zero_le_one) t) hτ
      simpa [Set.indicator_of_mem hτt] using this
    unfold ws_ind_sum
    simp only [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => norm_sum_le _ _).trans ?_)
    refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun l _ =>
      ws_pair_pt hd hPK hK hδp hT hsm m hG0 hG hXb i l ht' htN htJ hv0 hv1).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hgi : IntegrableOn (fun t => (n : ℝ) * n * (2 * Cs * G) *
      ∑ τ ∈ J, (Ioo τ (τ + δ)).indicator (fun _ => (1 : ℝ)) t) (Icc 0 p.T) :=
    (integrable_finsetSum J (fun τ _ => (IntegrableOn.indicator (integrableOn_const (C := (1 : ℝ))) measurableSet_Ioo))).const_mul _
  have hmain := norm_integral_le_of_norm_le hgi hbound
  have hval : ∫ t in Icc 0 p.T, (n : ℝ) * n * (2 * Cs * G) *
      ∑ τ ∈ J, (Ioo τ (τ + δ)).indicator (fun _ => (1 : ℝ)) t =
      δ * ((n : ℝ) * n * (2 * Cs * G) * (J.card : ℝ)) := by
    rw [integral_const_mul, integral_finsetSum J (fun τ _ => IntegrableOn.indicator (integrableOn_const (C := (1 : ℝ))) measurableSet_Ioo)]
    have hτ : ∀ τ ∈ J, ∫ t in Icc 0 p.T, (Ioo τ (τ + δ)).indicator (fun _ => (1 : ℝ)) t = δ := by
      intro τ hτ
      have hτJ := hJ τ hτ
      obtain ⟨-, -, -, -, -, -, -, hRT, -⟩ := ws_gap_props hJ (t := τ) ⟨hτJ.1.le, hτJ.2.le⟩
      exact (ws_int_ind (f := fun _ => (1 : ℝ)) hτJ.1.le ((hsm τ hτ).le.trans hRT) hδp).trans (by simp)
    rw [Finset.sum_congr rfl hτ]
    simp only [Finset.sum_const, nsmul_eq_mul]
    ring
  rw [hrep M, hrep (ws_RS p.T J K δ), ← integral_sub (hint M hMc) (hint _ hRSc)]
  rw [Real.norm_eq_abs] at hmain
  exact hmain.trans_eq hval

end ChaosF.Proofs
