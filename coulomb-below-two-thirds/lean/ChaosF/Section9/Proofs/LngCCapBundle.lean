module

public import ChaosF.Section3.Proofs.CpBalInt
public import ChaosF.Section9.Proofs.LngCCapFam
public import ChaosF.Section9.Proofs.LngCCapAppend
public import ChaosF.Section9.Proofs.LngCCapSource
public import ChaosF.Section9.Proofs.LngBInhData
public import ChaosF.Section9.Proofs.LngBMembers

/-! Assemble the source boxes and their lists on a consecutive collection of slabs. -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block Entries sc eW)
open S9 MeasureTheory Set Classical Filter Topology

set_option maxHeartbeats 600000 in
theorem lngC_cap_bundle {N : ℕ} {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ} (P Q : Pm)
    (D : Block N) (hR' : Ready P D T pad Cf cf f) (H : Entries N) (hH : IsHistory D H)
    {n : ℕ} {t : ℝ} (hc : Current D H n t) (hN2 : 2 ≤ N) (hx3 : (3:ℝ) ≤ N)
    (hpadD : D.tf < pad) (ht1 : t ≤ 1) (hCvN2 : |Cf| + 1 ≤ (N:ℝ)^2)
    (hmk : ∀ i, ∀ x ∈ Icc 0 t, ‖D.γ x i‖ ≤ (N : ℝ) ^ 3)
    (hvel : ∀ u ∈ Icc 0 t, ∀ i, u ≤ entry D H i → ‖(D.γ u i).2 - (D.bar u i).2‖ ≤ 2 * sc xf N)
    (z U w a α β Jc C₀ : ℝ) (M : ℕ) (hM : 7 ≤ M) (hLv : 8 ≤ Q.Lv N)
    (hcut : sc xb N ≤ lngC_width N z U) (hU0 : 0 < U) (hw0 : 0 < w)
    (hwW : w ≤ sc eW N) (hwU : w ≤ U / 8)
    (ha0 : 0 < a) (hal : a ≤ lngC_slabLen N z U) (hlen : lngC_slabLen N z U ≤ sc xT N)
    (hwidth : 4 * a * w ≤ Q.Lv N * lngC_width N z U)
    (hα0 : 0 ≤ α) (hαβ : α ≤ β) (hβt : β ≤ t)
    (hcentral : 3 * Jc * (D.ε / sc eW N) ≤ α ∧ β ≤ t - 3 * Jc * (D.ε / sc eW N))
    (h8Cv : 8 * ((|Cf| + 1) * t) ≤ U) (hxu : 2 * sc xf N ≤ U)
    (hsmall : 16 * (100 * logScale N) * (2 * sc xf N) ≤ U / 8)
    (hC₀ : 0 ≤ C₀) (hcore : ∀ y : Pos, ‖coreForce D.ζ D.ε y‖ ≤ C₀ / (D.ε + ‖y‖) ^ 2) :
    ∃ B : rf_Box, B.U = U ∧ B.w = w ∧ B.s = Work.s (lngB_inh_par D) N ∧ B.a = a ∧
      B.α = α ∧ B.β = β ∧ rf_BoxOK N (lngC_cap_par D Jc) t (100 * logScale N) (|Cf| + 1) B ∧
      lngC_cap_Fam Q D H z U M ((C₀ * Real.exp 2 + 1) * lngC_cap_QQ D H n t B) α β := by
  have : NeZero N := ⟨by omega⟩
  have hphys := hR'.physical
  have htf : t ≤ D.tf := hc.2.2.1
  have ht0 : 0 ≤ t := hc.2.1
  have hxpos : (0 : ℝ) < N := by linarith
  have hx1 : (1 : ℝ) ≤ N := by linarith
  have hsW : 0 < sc eW N := Real.rpow_pos_of_pos hxpos _
  have hw1 : w ≤ 1 := hwW.trans (Real.rpow_le_one_of_one_le_of_nonpos hx1 (by norm_num [eW, eta]))
  have ha1 : a ≤ 1 := hal.trans (hlen.trans
    (Real.rpow_le_one_of_one_le_of_nonpos hx1 (by norm_num [xT, eta])))
  have hε : 0 < D.ε := block_eps_pos D hN2
  have hcharge : 0 < charge N := inv_pos.mpr hxpos
  have hC : 0 < C₀ * Real.exp 2 + 1 := by positivity
  let Cv := |Cf| + 1
  have hCv : 0 < Cv := by unfold Cv; positivity
  let s := Work.s (lngB_inh_par D) N
  have hs2 : s ^ 2 = charge N / D.ε := Real.sq_sqrt (div_pos hcharge hε).le
  have hspos : 0 < s := Real.sqrt_pos.mpr (div_pos hcharge hε)
  obtain ⟨ns, hns⟩ : ∃ ns : ℕ, ns = ⌊(β - α) / a⌋₊ + 1 := ⟨_, rfl⟩
  have hq0 : 0 ≤ (β - α) / a := div_nonneg (sub_nonneg.2 hαβ) ha0.le
  have hnle : ∀ m < ns, α + m * a ≤ β := by
    intro m hm
    have h1 : m ≤ ⌊(β - α) / a⌋₊ := by omega
    have h2 : (m : ℝ) ≤ (β - α) / a := (Nat.cast_le.2 h1).trans (Nat.floor_le hq0)
    rw [le_div_iff₀ ha0] at h2
    linarith
  have hnge : β ≤ α + ns * a := by
    have h1 := Nat.lt_floor_add_one ((β - α) / a)
    have h2 : (β - α) / a < (ns : ℝ) := by rw [hns]; push_cast; exact h1
    rw [div_lt_iff₀ ha0] at h2
    linarith
  have hncard : (ns : ℝ) ≤ (β - α) / a + 1 := by
    rw [hns]; push_cast
    linarith [Nat.floor_le hq0]
  obtain ⟨σf, hσf⟩ : ∃ σf : ℕ → ℝ, ∀ m, σf m = α + m * a := ⟨_, fun _ => rfl⟩
  obtain ⟨τf, hτf⟩ : ∃ τf : ℕ → ℝ, ∀ m, τf m = min β (α + (m + 1) * a) := ⟨_, fun _ => rfl⟩
  have hσα : ∀ m, α ≤ σf m := fun m => by
    rw [hσf]; exact le_add_of_nonneg_right (mul_nonneg m.cast_nonneg ha0.le)
  have hστ : ∀ m < ns, σf m ≤ τf m := fun m hm => by
    rw [hσf, hτf]; exact le_min (hnle m hm) (by linarith)
  have hτβ : ∀ m, τf m ≤ β := fun m => by rw [hτf]; exact min_le_left _ _
  have hτσ : ∀ m, τf m ≤ σf m + a := fun m => by
    rw [hσf, hτf]; exact (min_le_right _ _).trans (le_of_eq (by ring))
  have hslab : ∀ m, m < ns → ∃ (𝒞 : Finset cp_Lat) (j : cp_Lat → Fin N) (X V Xd Vd : cp_Lat → ℝ → Pos) (J : Finset ℝ),
      σf m ∈ J ∧ τf m ∈ J ∧ (∀ x ∈ J, x ∈ Icc 0 t) ∧
      (∀ e ∈ 𝒞, ∀ a' b' : ℝ, 0 ≤ a' → a' < b' → b' ≤ t → Disjoint (Ioo a' b') (J : Set ℝ) →
        ContDiffOn ℝ 1 (X e) (Icc a' b') ∧ ContDiffOn ℝ 1 (V e) (Icc a' b')) ∧
      (∀ e ∈ 𝒞, Continuous (X e) ∧ Continuous (V e)) ∧
      (∀ u ∈ Ioo 0 t, u ∉ J → ∀ e ∈ 𝒞, HasDerivAt (X e) (Xd e u) u ∧
        HasDerivAt (V e) (Vd e u) u ∧ ‖Vd e u‖ ≤ Cv ∧ 16 * (100 * logScale N) * ‖Xd e u - V e u‖ ≤ U / 8) ∧
      (∀ u ∈ Icc 0 t, ∀ e ∈ 𝒞, U / 4 ≤ ‖w • (mx_pt e).2 - V e u‖ ∧ ‖X e u‖ ≤ (N : ℝ) ^ 6) ∧
      (∀ u ∈ Icc 0 t, ∀ e ∈ 𝒞, ‖w • (mx_pt e).2 - V e u‖ ≤ 8 * U) ∧
      (∀ e ∈ 𝒞, ∀ u ∈ Icc (σf m) (τf m), u < entry D H (j e) → X e u = (D.γ u (j e)).1 ∧ V e u = (D.bar u (j e)).2) ∧
      (∀ u ∈ Icc 0 t, ∀ v ∈ Icc 0 t, ∀ e ∈ 𝒞, ‖V e u - V e v‖ ≤ U / 8) ∧
      lngC_cap_Fam Q D H z U M
        (∑ e ∈ 𝒞, lngC_cap_om D H U w a (σf m) (τf m) e (j e)) (σf m) (τf m) := by
    intro m hm
    have hσ0 : 0 ≤ σf m := hα0.trans (hσα m)
    have hτt : τf m ≤ t := (hτβ m).trans hβt
    have hσt : σf m ≤ t := (hστ m hm).trans hτt
    have hσT : σf m + lngC_slabLen N z U ≤ 3 * sc xT N := by
      linarith [hphys.range.2]
    obtain ⟨𝒞, jm, hbox, -, hfam⟩ := lngC_cap_fam Q D hphys hN2 hpadD H z U w a (σf m) (τf m)
      M hM hLv hcut hU0 hw0 hw1 (by linarith) ha0 ha1 hal hwidth hσ0 (hστ m hm)
      (hτt.trans htf) (hτt.trans ht1) (hτσ m) hσT
      (fun u hu i => hmk i u ⟨hu.1, hu.2.trans hτt⟩)
      (fun u hu i he => (hvel u ⟨hu.1, hu.2.trans hτt⟩ i he).trans hxu)
    obtain ⟨X, V, Xd, Vd, J, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ :=
      lngC_cap_src D P hR' H hx3 hCvN2 hpadD ht0 htf ht1 hmk hvel hw0 hwU h8Cv hsmall
        hσ0 (hστ m hm) hτt 𝒞 jm hbox
    exact ⟨𝒞, jm, X, V, Xd, Vd, J, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hfam⟩
  choose! 𝒞 jm X V Xd Vd J h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hfam using hslab
  obtain ⟨B, hBdef⟩ : ∃ B : rf_Box, B = ⟨U, w, s, a, α, β, ns, 𝒞, X, V, Xd, Vd, (Finset.range ns).biUnion J⟩ :=
    ⟨_, rfl⟩
  have hBσ : ∀ m, B.σ m = σf m := fun m => by rw [hBdef, hσf]; rfl
  have hBσ' : ∀ m, B.σ' m = τf m := fun m => by rw [hBdef, hτf]; rfl
  have hBM : ∀ m, m ∈ B.M ↔ m < ns := fun m => by rw [hBdef]; exact Finset.mem_range
  have hBJ : ∀ u, u ∈ B.J ↔ ∃ m < ns, u ∈ J m := fun u => by
    rw [hBdef]; simp
  have hBOK : rf_BoxOK N (lngC_cap_par D Jc) t (100 * logScale N) Cv B := by
    have eU : B.U = U := by rw [hBdef]
    have ew : B.w = w := by rw [hBdef]
    have ea : B.a = a := by rw [hBdef]
    have es : B.s = s := by rw [hBdef]
    have eα : B.α = α := by rw [hBdef]
    have eβ : B.β = β := by rw [hBdef]
    have en : B.n = ns := by rw [hBdef]
    have e𝒞 : B.𝒞 = 𝒞 := by rw [hBdef]
    have eX : B.X = X := by rw [hBdef]
    have eV : B.V = V := by rw [hBdef]
    have eXd : B.Xd = Xd := by rw [hBdef]
    have eVd : B.Vd = Vd := by rw [hBdef]
    refine
      { U_pos := eU ▸ hU0, Vb_nn := hCv.le, Vb_small := eU ▸ h8Cv, w_pos := ew ▸ hw0, w_le := ew ▸ hwW,
        a_pos := ea ▸ ha0, s_pos := es ▸ hspos, s_sq := ?_, le := by rw [eα, eβ]; exact hαβ,
        central := ?_, n_le := by rw [en, eα, ea, eβ]; exact hnle, n_ge := by rw [eβ, eα, en, ea]; exact hnge,
        n_card := by rw [en, eβ, eα, ea]; exact hncard, J_sub := ?_, J_end := ?_, c1 := ?_, cont := ?_,
        deriv := ?_, pos := ?_, osc := ?_ }
    · rw [es, hs2]
      show charge N / D.ε = charge N / D.ε / (sc eW N) ^ 2 * (sc eW N) ^ 2
      rw [div_mul_cancel₀]
      exact pow_ne_zero _ hsW.ne'
    · rw [eα, eβ]
      exact hcentral
    · intro x hx
      obtain ⟨m, hm, hx'⟩ := (hBJ x).1 hx
      exact h3 m hm x hx'
    · intro m hm
      have hm' := (hBM m).1 hm
      exact ⟨(hBJ _).2 ⟨m, hm', hBσ m ▸ h1 m hm'⟩, (hBJ _).2 ⟨m, hm', hBσ' m ▸ h2 m hm'⟩⟩
    · intro m hm e he a' b' ha' hab hb' hdis
      have hm' := (hBM m).1 hm
      rw [e𝒞] at he
      rw [eX, eV]
      refine h4 m hm' e he a' b' ha' hab hb' (hdis.mono_right fun x hx => ?_)
      exact Finset.mem_coe.2 ((hBJ x).2 ⟨m, hm', Finset.mem_coe.1 hx⟩)
    · intro m hm e he
      rw [e𝒞] at he
      rw [eX, eV]
      exact h5 m ((hBM m).1 hm) e he
    · intro u hu huJ m hm e he
      have hm' := (hBM m).1 hm
      rw [e𝒞] at he
      rw [eX, eV, eXd, eVd, eU]
      exact h6 m hm' u hu (fun h => huJ ((hBJ u).2 ⟨m, hm', h⟩)) e he
    · intro u hu m hm e he
      have hm' := (hBM m).1 hm
      rw [e𝒞] at he
      rw [eX, eV, ew, eU]
      exact ⟨(h7 m hm' u hu e he).1, h8 m hm' u hu e he, (h7 m hm' u hu e he).2.trans (le_of_eq (by norm_num))⟩
    · intro u hu u' hu' m hm e he
      have hm' := (hBM m).1 hm
      rw [e𝒞] at he
      rw [eV, eU]
      exact h10 m hm' u hu u' hu' e he
  -- the weights
  obtain ⟨A, hAdef⟩ : ∃ A : Finset (Fin N), A = before D H n := ⟨_, rfl⟩
  obtain ⟨Fq, hQ⟩ : ∃ Fq : ℝ → Fin N → ℝ, ∀ u i, Fq u i =
      cp_Qp D.ε B.s B.w B.M B.σ B.σ' (fun _ => B.a) B.𝒞 B.X u (D.γ u i).1 (D.γ u i).2 := ⟨_, fun _ _ => rfl⟩
  obtain ⟨G, hGdef⟩ : ∃ G : ℝ → ℝ, ∀ u, G u = ∑ i ∈ Sparse.members A (entry D H) u, Fq u i := ⟨_, fun _ => rfl⟩
  have hQ0 : ∀ u i, 0 ≤ Fq u i := fun u i => by rw [hQ]; exact cp_Qp_nonneg hε _ _ _
  have hG0 : ∀ u, 0 ≤ G u := fun u => by
    rw [hGdef]; exact Finset.sum_nonneg fun i _ => hQ0 u i
  have hγc : ∀ i, ContinuousOn (fun u => (D.γ u i).1) (Icc 0 t) ∧
      ContinuousOn (fun u => (D.γ u i).2) (Icc 0 t) := fun i => cp_IS_cont (lngB_inh_sys hphys htf) i
  have hQI : ∀ i, IntervalIntegrable (fun u => Fq u i) volume 0 t := fun i => by
    have e : (fun u => Fq u i) = fun u =>
        cp_Qp D.ε B.s B.w B.M B.σ B.σ' (fun _ => B.a) B.𝒞 B.X u (D.γ u i).1 (D.γ u i).2 := funext fun u => hQ u i
    rw [e]
    exact (cp_PC_Qp hε _ _ _ _ _ _ (fun m hm e he => (hBOK.cont m hm e he).1) _ _ (hγc i).1
      (hγc i).2).intervalIntegrable_of le_rfl ht0 le_rfl
  have hGI : IntervalIntegrable G volume 0 t := by
    have e : G = fun u => ∑ i ∈ A, (Ici (entry D H i)).indicator (fun u => Fq u i) u := by
      funext u
      rw [hGdef]
      unfold Sparse.members
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun i _ => by simp [Set.indicator_apply]
    have hi : ∀ i ∈ A, IntervalIntegrable ((Ici (entry D H i)).indicator (fun u => Fq u i)) volume 0 t := by
      intro i _
      have h := hQI i
      rw [intervalIntegrable_iff] at h ⊢
      exact h.indicator measurableSet_Ici
    rw [e]
    have := IntervalIntegrable.sum A (f := fun i => (Ici (entry D H i)).indicator (fun u => Fq u i)) hi
    simpa only [Finset.sum_fn] using this
  have hGsub : ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ t → IntervalIntegrable G volume x y := fun x y hx hxy hy => by
    refine hGI.mono_set ?_
    rw [uIcc_of_le hxy, uIcc_of_le ht0]
    exact Icc_subset_Icc hx hy
  have hcur : ∀ u, 0 ≤ u → u < t → cur D H u ⊆ A ∧ Sparse.members A (entry D H) u = cur D H u := by
    intro u hu hut
    rw [hAdef]
    exact ⟨lngB_cur_subset D H hH hc hut, lngB_members_prefix D H hH hc ⟨hu, hut⟩⟩
  have hslabQ : ∀ m, m < ns → ∑ e ∈ 𝒞 m, lngC_cap_om D H U w a (σf m) (τf m) e (jm m e) ≤
      (C₀ * Real.exp 2 + 1) * ∫ u in (σf m)..(τf m), G u := by
    intro m hm
    have hσ0 : 0 ≤ σf m := hα0.trans (hσα m)
    have hτt : τf m ≤ t := (hτβ m).trans hβt
    have hGm := hGsub _ _ hσ0 (hστ m hm) hτt
    have h := lngC_cap_slab D hphys hN2 hpadD H A (C₀ := C₀) (s := s) (w := w) (U := U) (a := a) (σ := σf m)
      (τ2 := τf m) (t := t) hC₀ hε hcore hs2 hw0 ha0 hσ0 (hστ m hm) hτt htf
      hcur (𝒞 m) (jm m) (X m) (fun e he u hu hlt => (h9 m hm e he u hu hlt).1) G hGm (by
        intro u hu
        have hu0 : 0 ≤ u := hσ0.trans hu.1.le
        have hut : u < t := lt_of_lt_of_le hu.2 hτt
        rw [hGdef, (hcur u hu0 hut).2]
        refine Finset.sum_le_sum fun i _ => le_of_eq ?_
        rw [hQ]
        unfold cp_Qp
        have hmM : m ∈ B.M := (hBM m).2 hm
        have huI : u ∈ Ico (B.σ m) (B.σ' m) := by rw [hBσ, hBσ']; exact ⟨hu.1.le, hu.2⟩
        have hf : B.M.filter (fun m' => u ∈ Ico (B.σ m') (B.σ' m')) = {m} := by
          ext m'
          rw [Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ⟨-, h'⟩
            by_contra hne
            have key : ∀ p q : ℕ, p < q → B.σ' p ≤ B.σ q := by
              intro p q hpq
              rw [hBσ, hBσ', hσf, hτf]
              refine (min_le_right _ _).trans ?_
              have : (p : ℝ) + 1 ≤ q := by exact_mod_cast hpq
              have := mul_le_mul_of_nonneg_right this ha0.le
              linarith
            rcases lt_or_gt_of_ne hne with h | h
            · exact absurd (h'.2.trans_le ((key _ _ h).trans huI.1)) (lt_irrefl u)
            · exact absurd (huI.2.trans_le ((key _ _ h).trans h'.1)) (lt_irrefl u)
          · rintro rfl
            exact ⟨hmM, huI⟩
        have hf0 : ({0} : Finset ℕ).filter (fun _ => u ∈ Ico (σf m) (τf m)) = {0} := by
          rw [Finset.filter_true_of_mem]
          exact fun _ _ => ⟨hu.1.le, hu.2⟩
        rw [hf, hf0, Finset.sum_singleton, Finset.sum_singleton, hBσ, hBdef])
    refine h.trans (mul_le_mul_of_nonneg_right (by linarith) ?_)
    exact intervalIntegral.integral_nonneg (hστ m hm) fun u _ => hG0 u
  -- concatenation
  have hchain : ∀ k, k ≤ ns → lngC_cap_Fam Q D H z U M
      ((C₀ * Real.exp 2 + 1) * ∫ u in α..(min β (α + k * a)), G u) α (min β (α + k * a)) := by
    intro k
    induction k with
    | zero =>
      intro _
      have e : min β (α + ((0:ℕ):ℝ) * a) = α := by
        rw [Nat.cast_zero, zero_mul, add_zero, min_eq_right hαβ]
      rw [e, intervalIntegral.integral_same, mul_zero]
      exact lngC_cap_point_fam le_rfl
    | succ k ih =>
      intro hk
      have hk' : k < ns := by omega
      have e1 : min β (α + k * a) = σf k := by rw [hσf, min_eq_right (hnle k hk')]
      have e2 : min β (α + ((k + 1 : ℕ) : ℝ) * a) = τf k := by rw [hτf]; push_cast; rfl
      have ih' := ih (by omega)
      rw [e1] at ih'
      rw [e2]
      have hσ0 : 0 ≤ σf k := hα0.trans (hσα k)
      have hτt : τf k ≤ t := (hτβ k).trans hβt
      have h := lngC_cap_append hphys hN2 hpadD ih' (hfam k hk') hα0 (hσα k) (hστ k hk') (hτt.trans htf)
      have hb : (C₀ * Real.exp 2 + 1) * (∫ u in α..(σf k), G u) +
          ∑ e ∈ 𝒞 k, lngC_cap_om D H U w a (σf k) (τf k) e (jm k e) ≤
          (C₀ * Real.exp 2 + 1) * ∫ u in α..(τf k), G u := by
        rw [← intervalIntegral.integral_add_adjacent_intervals
          (hGsub α (σf k) hα0 (hσα k) ((hστ k hk').trans hτt)) (hGsub (σf k) (τf k) hσ0 (hστ k hk') hτt), mul_add]
        exact add_le_add le_rfl (hslabQ k hk')
      exact lngC_cap_mono h hb
  have hfinal := hchain ns le_rfl
  rw [min_eq_left hnge] at hfinal
  have hQQ : ∫ u in α..β, G u ≤ lngC_cap_QQ D H n t B := by
    have e : lngC_cap_QQ D H n t B = ∫ u in (0:ℝ)..t, G u := by
      unfold lngC_cap_QQ
      refine intervalIntegral.integral_congr fun u _ => ?_
      rw [hGdef, hAdef]
      exact Finset.sum_congr rfl fun i _ => (hQ u i).symm
    rw [e]
    exact intervalIntegral.integral_mono_interval hα0 hαβ hβt (ae_of_all _ hG0) hGI
  exact ⟨B, by rw [hBdef], by rw [hBdef], by rw [hBdef], by rw [hBdef],
    by rw [hBdef], by rw [hBdef], hBOK, lngC_cap_mono hfinal (mul_le_mul_of_nonneg_left hQQ hC.le)⟩

end ChaosF.Proofs
