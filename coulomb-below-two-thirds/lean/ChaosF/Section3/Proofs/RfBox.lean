module

public import ChaosF.Section3.Proofs.RfBoxA

/-! # Part F, Section 3: `rf_box_piece` (FILE RfBox, prefix `rf_bx_`)

Per slab: the tubes of `rf_sl_fam` with the box width `w = sc eW N / J₂`, the sources of `cp_cap_src` for the boxes of positive
weight, and the bound of the box impulses by `cp_Qp` (`cp_cap_point`).  The slabs are concatenated by `rf_Fam_append`. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 S3.Entries MeasureTheory Set Classical Filter Topology

variable {N : ℕ} {T pad : ℝ} {f : ℝ → Phase → ℝ}

theorem rf_box_piece : rf_boxStmt := by
  intro ζ hζ T pad Cf cf m₀ m₁
  obtain ⟨C₀, hC₀, hcore⟩ := cp_cap_core ζ hζ
  refine ⟨6, fun K CR hK hCR => ?_⟩
  have hC : 0 < C₀ * Real.exp 2 + 1 := by
    have := mul_nonneg hC₀ (Real.exp_pos 2).le
    linarith
  by_cases hp0 : 0 < pad
  swap
  · exact ⟨C₀ * Real.exp 2 + 1, 4, hC, by norm_num, 0, fun f N _ _ D _ hR' => absurd hR'.data.pad_pos hp0⟩
  obtain ⟨Cv, hCv, N₁, hsrcS⟩ := cp_cap_src ζ hζ T pad Cf cf m₀ m₁ K CR 100 hK hCR
  obtain ⟨N₃, hNum⟩ := mk_numeric CR hCR
  obtain ⟨C₁, c₁, hC₁, hc₁, mR, N₂, hR⟩ := hK m₀ m₁ CR (by linarith)
  obtain ⟨N₄, hsl⟩ := rf_sl_num
  obtain ⟨N₅, hN₅⟩ := cp_cap_scale 0 0 pad hp0
  refine ⟨C₀ * Real.exp 2 + 1, 4, hC, by norm_num, max (max (max N₁ N₃) (max (max N₄ N₅) 3)) N₂, ?_⟩
  intro f N hN' hN2 D hζD hR' H hH n t hP g hg hcg l U hU5 hαβ0
  have hN₂ : N₂ ≤ N := (le_max_right _ _).trans hN'
  have hN : max (max N₁ N₃) (max (max N₄ N₅) 3) ≤ N := (le_max_left _ _).trans hN'
  have hN₁ : N₁ ≤ N := (le_max_left _ _).trans ((le_max_left _ _).trans hN)
  have hN₃ : N₃ ≤ N := (le_max_right _ _).trans ((le_max_left _ _).trans hN)
  have hN₄ : N₄ ≤ N := (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hN))
  have hN₅' : N₅ ≤ N := (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hN))
  have hN3n : 3 ≤ N := (le_max_right _ _).trans ((le_max_right _ _).trans hN)
  have : NeZero N := ⟨by omega⟩
  have hx3 : (3 : ℝ) ≤ N := by exact_mod_cast hN3n
  have hx1 : (1 : ℝ) ≤ N := by linarith
  have hxpos : (0 : ℝ) < N := by linarith
  have hphys := hR'.physical
  have htf : t ≤ D.tf := hP.1.2.2.1
  have ht0 : 0 ≤ t := hP.1.2.1
  obtain ⟨hβ1, hβ2⟩ := hphys.beta
  obtain ⟨-, -, -, hN4, hH1, hHW⟩ := hNum N hN₃ hN3n D.β hβ1 hβ2
  have ht2 : t ≤ 2 * sc eH N := htf.trans hphys.range.2
  have ht1 : t ≤ 1 := ht2.trans hH1
  have hpadD : D.tf < pad := lt_of_le_of_lt hphys.range.2 (hN₅ N hN₅').1
  have hM : 8 / D.ε ^ 2 * t ≤ (N : ℝ) ^ 2 := by
    have hε : D.ε = coreRadius D.β N := rfl
    rw [hε]
    have hnn : 0 ≤ 8 / coreRadius D.β N ^ 2 := by positivity
    exact (mul_le_mul_of_nonneg_left ht2 hnn).trans hN4
  have hmk := mk_box D hphys hN2 hx3 hR'.box ht0 htf ht1 hM
  have hg' : g ≤ EStar := hg.1.2
  obtain ⟨hUc, hsep, hθH, hJ1, hθ0⟩ := hsl N hN₄ hN2 g hcg hg' false
  have hJr : Jr N false g = J2 N g := rfl
  have hJ0 : 0 < J2 N g := lt_of_lt_of_le one_pos (hJr ▸ hJ1)
  have hJ21 : 1 ≤ J2 N g := hJr ▸ hJ1
  rw [hJr] at hsep
  have hsH : 0 < sc eH N := Real.rpow_pos_of_pos hxpos _
  have hsW : 0 < sc eW N := Real.rpow_pos_of_pos hxpos _
  have hsD : 0 < sc (eD EStar) N := Real.rpow_pos_of_pos hxpos _
  have hUc0 : 0 < Uc N false g := Real.rpow_pos_of_pos hxpos _
  have hUlow : Uc N false g / 2 ≤ U := by
    show Uc N false g / 2 ≤ 2 ^ l * (Uc N false g / 2)
    exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
  have hWU : 8 * sc eW N ≤ U := by linarith
  have hU0 : 0 < U := lt_of_lt_of_le (by positivity) hWU
  have hε : 0 < D.ε := block_eps_pos D hN2
  have hε1 : D.ε ≤ 1 := by
    have e : D.ε = coreRadius D.β N := rfl
    rw [e, coreRadius]
    exact Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith)
  have hcharge : 0 < charge N := by
    change 0 < (N : ℝ)⁻¹
    exact inv_pos.2 hxpos
  have hL1 := rf_one_le_log hN2
  -- the sizes
  obtain ⟨s, hsdef⟩ : ∃ s : ℝ, s = Real.sqrt (charge N / D.ε) := ⟨_, rfl⟩
  have hs2 : s ^ 2 = charge N / D.ε := by rw [hsdef]; exact Real.sq_sqrt (div_pos hcharge hε).le
  have hspos : 0 < s := by rw [hsdef]; exact Real.sqrt_pos.2 (div_pos hcharge hε)
  obtain ⟨w, hwdef⟩ : ∃ w : ℝ, w = sc eW N / J2 N g := ⟨_, rfl⟩
  have hw0 : 0 < w := by rw [hwdef]; exact div_pos hsW hJ0
  have hwW : w ≤ sc eW N := by rw [hwdef]; exact div_le_self hsW.le hJ21
  have hw1 : w ≤ 1 := hwW.trans (Real.rpow_le_one_of_one_le_of_nonpos hx1 (by unfold eW eta; norm_num))
  obtain ⟨a, hadef⟩ : ∃ a : ℝ, a = thetaR N false g / max 1 U := ⟨_, rfl⟩
  have ha0 : 0 < a := by rw [hadef]; exact div_pos hθ0 (lt_of_lt_of_le one_pos (le_max_left _ _))
  have haθ : a ≤ thetaR N false g := by rw [hadef]; exact div_le_self hθ0.le (le_max_left _ _)
  have haH : a ≤ sc eH N := haθ.trans hθH
  have ha1 : a ≤ 1 := haH.trans (by linarith)
  obtain ⟨α, hαdef⟩ : ∃ α : ℝ, α = 3 * rf_Jc N g * (rf_par D g).τ0 := ⟨_, rfl⟩
  obtain ⟨β, hβdef⟩ : ∃ β : ℝ, β = t - 3 * rf_Jc N g * (rf_par D g).τ0 := ⟨_, rfl⟩
  have hαβ : α ≤ β := by rw [hαdef, hβdef]; exact hαβ0
  have h3J : 0 ≤ 3 * rf_Jc N g * (rf_par D g).τ0 := by
    have h1 : 0 ≤ rf_Jc N g := mul_nonneg (Real.rpow_nonneg hxpos.le _) hJ0.le
    have h2 : 0 ≤ (rf_par D g).τ0 := (div_pos hε hsW).le
    positivity
  have hα0 : 0 ≤ α := by rw [hαdef]; exact h3J
  have hβt : β ≤ t := by rw [hβdef]; linarith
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
  have h8Cv : 8 * (Cv * t) ≤ U ∨ ns = 0 := by
    refine Or.inl ?_
    have h := hsrcS f N hN₁ hN2 D hζD hR' H hH n t hP w U 100 0 a 0 hw0 hwW hWU (by norm_num)
      (by linarith) le_rfl le_rfl (le_min ht0 (by linarith)) ∅ (fun _ => 0) (by simp) (by simp)
    exact h.1
  replace h8Cv : 8 * (Cv * t) ≤ U := by
    rcases h8Cv with h | h
    · exact h
    · omega
  -- the slabs
  have hslab : ∀ m, m < ns → ∃ (𝒞 : Finset cp_Lat) (j : cp_Lat → Fin N) (X V Xd Vd : cp_Lat → ℝ → Pos) (J : Finset ℝ),
      σf m ∈ J ∧ τf m ∈ J ∧ (∀ x ∈ J, x ∈ Icc 0 t) ∧
      (∀ e ∈ 𝒞, ∀ a' b' : ℝ, 0 ≤ a' → a' < b' → b' ≤ t → Disjoint (Ioo a' b') (J : Set ℝ) →
        ContDiffOn ℝ 1 (X e) (Icc a' b') ∧ ContDiffOn ℝ 1 (V e) (Icc a' b')) ∧
      (∀ e ∈ 𝒞, Continuous (X e) ∧ Continuous (V e)) ∧
      (∀ u ∈ Ioo 0 t, u ∉ J → ∀ e ∈ 𝒞, HasDerivAt (X e) (Xd e u) u ∧
        HasDerivAt (V e) (Vd e u) u ∧ ‖Vd e u‖ ≤ Cv ∧ 16 * (100 * logScale N) * ‖Xd e u - V e u‖ ≤ U / 8) ∧
      (∀ u ∈ Icc 0 t, ∀ e ∈ 𝒞, U / 4 ≤ ‖w • (mx_pt e).2 - V e u‖ ∧ ‖X e u‖ ≤ (N : ℝ) ^ (2 * 3)) ∧
      (∀ u ∈ Icc 0 t, ∀ e ∈ 𝒞, ‖w • (mx_pt e).2 - V e u‖ ≤ 8 * U) ∧
      (∀ e ∈ 𝒞, ∀ u ∈ Icc (σf m) (τf m), u < H.entry D (j e) → X e u = (D.γ u (j e)).1 ∧ V e u = (D.bar u (j e)).2) ∧
      rf_Fam D H 4 U a (4 * (thetaR N false g * sc eW N / J2 N g)) ((N : ℝ) ^ 6)
        (∑ e ∈ 𝒞, rf_sl_om D H U w a (σf m) (τf m) e (j e)) (σf m) (τf m) := by
    intro m hm
    have hσ0 : 0 ≤ σf m := hα0.trans (hσα m)
    have hτt : τf m ≤ t := (hτβ m).trans hβt
    have hσt : σf m ≤ t := (hστ m hm).trans hτt
    have hW' : 2 * a * w + sc eb N + 8 * sc eH N * sc (eD EStar) N ≤
        4 * (thetaR N false g * sc eW N / J2 N g) := by
      have h0 : 0 ≤ thetaR N false g * sc eW N / J2 N g := div_nonneg (mul_nonneg hθ0.le hsW.le) hJ0.le
      have h1 : a * w ≤ thetaR N false g * sc eW N / J2 N g := by
        rw [hwdef, mul_div_assoc]
        exact mul_le_mul_of_nonneg_right haθ (div_nonneg hsW.le hJ0.le)
      linarith
    have hpos : ∀ u ∈ Icc 0 t, ∀ j, D.kind j = .primary → u ≤ H.entry D j →
        ‖(D.γ u j).1 - (D.bar u j).1‖ ≤ 8 * sc eH N * sc (eD EStar) N := by
      intro u hu j hj hue
      have hRB := hR f hR'.data N hN₂ hN2 D hphys hR'.m₀_eq hR'.k_low hR'.k_up hR'.ref hR'.force H hH
      have h := hRB.position u ⟨hu.1, hu.2.trans htf⟩ j hue
      have hg4 : guard N (D.kind j) = 4 * sc (eD EStar) N := by rw [hj]; rfl
      rw [hg4] at h
      linarith
    obtain ⟨𝒞, jm, hjm, hpos𝒞, hfam⟩ := rf_sl_fam D hphys hN2 hpadD hx3 H htf ht1 hmk (by positivity) hpos
      U w a (σf m) (τf m) 4 a (4 * (thetaR N false g * sc eW N / J2 N g))
      hw0 hw1 (by linarith) ha0 ha1 hσ0 (hστ m hm) hτt (by linarith [hτσ m]) le_rfl
      (by linarith) hW' (by norm_num)
    have hbox : ∀ e ∈ 𝒞, ∃ u ∈ Icc (σf m) (τf m), u < H.entry D (jm e) ∧ ∃ i ∈ H.cur D u,
        D.r u i (jm e) ≤ D.bj (jm e) ∧ U / 2 ≤ ‖(D.γ u i).2 - (D.bar u (jm e)).2‖ ∧
        ‖(D.γ u i).2 - (D.bar u (jm e)).2‖ ≤ 2 * U ∧
        ∀ c : Fin 3, ⌊((D.γ u i).1 c - (u - σf m) * (D.γ u i).2 c) / (a * w)⌋ = e.1 c ∧
          ⌊(D.γ u i).2 c / w⌋ = e.2 c := by
      intro e he
      obtain ⟨u, hu, hent, hg0⟩ := rf_sl_wit D H U w a (σf m) (τf m) e (jm e) (hστ m hm) (hpos𝒞 e he)
      obtain ⟨i, hi, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hg0
      rw [Finset.mem_filter] at hi
      exact ⟨u, hu, hent, i, hi.1, hi.2⟩
    obtain ⟨-, X, V, Xd, Vd, J, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
      hsrcS f N hN₁ hN2 D hζD hR' H hH n t hP w U (100 * logScale N) (σf m) a (τf m) hw0 hwW hWU
        (by linarith) le_rfl hσ0 (hστ m hm) (le_min hτt (hτσ m)) 𝒞 jm hjm hbox
    exact ⟨𝒞, jm, X, V, Xd, Vd, J, h1, h2, h3, h4, h5, h6, h7, h8, h9, hfam⟩
  choose! 𝒞 jm X V Xd Vd J h1 h2 h3 h4 h5 h6 h7 h8 h9 hfam using hslab
  obtain ⟨B, hBdef⟩ : ∃ B : rf_Box, B = ⟨U, w, s, a, α, β, ns, 𝒞, X, V, Xd, Vd, (Finset.range ns).biUnion J⟩ :=
    ⟨_, rfl⟩
  have hBσ : ∀ m, B.σ m = σf m := fun m => by rw [hBdef, hσf]; rfl
  have hBσ' : ∀ m, B.σ' m = τf m := fun m => by rw [hBdef, hτf]; rfl
  have hBM : ∀ m, m ∈ B.M ↔ m < ns := fun m => by rw [hBdef]; exact Finset.mem_range
  have hBJ : ∀ u, u ∈ B.J ↔ ∃ m < ns, u ∈ J m := fun u => by
    rw [hBdef]; simp
  have hBOK : rf_BoxOK N (rf_par D g) t (100 * logScale N) Cv B := by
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
      exact ⟨le_of_eq (by rw [hαdef]; rfl), le_of_eq (by rw [hβdef]; rfl)⟩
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
      have key : ∀ x ∈ Icc (0:ℝ) t, ∀ y ∈ Icc (0:ℝ) t, x ≤ y → ‖V m e y - V m e x‖ ≤ U / 8 := by
        intro x hx y hy hxy
        refine (rf_bx_lip (Vd := Vd m e) (C := Cv) hCv.le (J m) (h5 m hm' e he).2
          (fun v hv hvJ => ?_) hx.1 hxy hy.2).trans ?_
        · have h := h6 m hm' v hv hvJ e he
          exact ⟨h.2.1, h.2.2.1⟩
        · have := mul_le_mul_of_nonneg_left (show y - x ≤ t by linarith [hx.1, hy.2]) hCv.le
          linarith
      rcases le_total u u' with h | h
      · rw [norm_sub_rev]; exact key u hu u' hu' h
      · exact key u' hu' u hu h
  -- the weights
  obtain ⟨A, hAdef⟩ : ∃ A : Finset (Fin N), A = H.before D n := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ → Fin N → ℝ, ∀ u i, Q u i =
      cp_Qp D.ε B.s B.w B.M B.σ B.σ' (fun _ => B.a) B.𝒞 B.X u (D.γ u i).1 (D.γ u i).2 := ⟨_, fun _ _ => rfl⟩
  obtain ⟨G, hGdef⟩ : ∃ G : ℝ → ℝ, ∀ u, G u = ∑ i ∈ Sparse.members A (H.entry D) u, Q u i := ⟨_, fun _ => rfl⟩
  have hQ0 : ∀ u i, 0 ≤ Q u i := fun u i => by rw [hQ]; exact cp_Qp_nonneg hε _ _ _
  have hG0 : ∀ u, 0 ≤ G u := fun u => by
    rw [hGdef]; exact Finset.sum_nonneg fun i _ => hQ0 u i
  have hγc : ∀ i, ContinuousOn (fun u => (D.γ u i).1) (Icc 0 t) ∧
      ContinuousOn (fun u => (D.γ u i).2) (Icc 0 t) := fun i => cp_IS_cont (mk_sys_univ D hphys htf) i
  have hQI : ∀ i, IntervalIntegrable (fun u => Q u i) volume 0 t := fun i => by
    have e : (fun u => Q u i) = fun u =>
        cp_Qp D.ε B.s B.w B.M B.σ B.σ' (fun _ => B.a) B.𝒞 B.X u (D.γ u i).1 (D.γ u i).2 := funext fun u => hQ u i
    rw [e]
    exact (cp_PC_Qp hε _ _ _ _ _ _ (fun m hm e he => (hBOK.cont m hm e he).1) _ _ (hγc i).1
      (hγc i).2).intervalIntegrable_of le_rfl ht0 le_rfl
  have hGI : IntervalIntegrable G volume 0 t := by
    have e : G = fun u => ∑ i ∈ A, (Ici (H.entry D i)).indicator (fun u => Q u i) u := by
      funext u
      rw [hGdef]
      unfold Sparse.members
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun i _ => by simp [Set.indicator_apply]
    have hi : ∀ i ∈ A, IntervalIntegrable ((Ici (H.entry D i)).indicator (fun u => Q u i)) volume 0 t := by
      intro i _
      have h := hQI i
      rw [intervalIntegrable_iff] at h ⊢
      exact h.indicator measurableSet_Ici
    rw [e]
    have := IntervalIntegrable.sum A (f := fun i => (Ici (H.entry D i)).indicator (fun u => Q u i)) hi
    simpa only [Finset.sum_fn] using this
  have hGsub : ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ t → IntervalIntegrable G volume x y := fun x y hx hxy hy => by
    refine hGI.mono_set ?_
    rw [uIcc_of_le hxy, uIcc_of_le ht0]
    exact Icc_subset_Icc hx hy
  have hcur : ∀ u, 0 ≤ u → u < t → H.cur D u ⊆ A ∧ Sparse.members A (H.entry D) u = H.cur D u := by
    intro u hu hut
    rw [hAdef]
    exact ⟨mk_cur_sub D H hH hP.1 hut, mk_cur D H hH hP.1 hu hut htf⟩
  have hslabQ : ∀ m, m < ns → ∑ e ∈ 𝒞 m, rf_sl_om D H U w a (σf m) (τf m) e (jm m e) ≤
      (C₀ * Real.exp 2 + 1) * ∫ u in (σf m)..(τf m), G u := by
    intro m hm
    have hσ0 : 0 ≤ σf m := hα0.trans (hσα m)
    have hτt : τf m ≤ t := (hτβ m).trans hβt
    have hGm := hGsub _ _ hσ0 (hστ m hm) hτt
    have h := rf_bx_slab D hphys hN2 hpadD H A (C₀ := C₀) (s := s) (w := w) (U := U) (a := a) (σ := σf m)
      (τ2 := τf m) (t := t) hC₀ hε (by rw [hζD]; exact hcore D.ε hε hε1) hs2 hw0 ha0 hσ0 (hστ m hm) hτt htf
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
  have hchain : ∀ k, k ≤ ns → rf_Fam D H 4 U a (4 * (thetaR N false g * sc eW N / J2 N g)) ((N : ℝ) ^ 6)
      ((C₀ * Real.exp 2 + 1) * ∫ u in α..(min β (α + k * a)), G u) α (min β (α + k * a)) := by
    intro k
    induction k with
    | zero =>
      intro _
      have e : min β (α + ((0:ℕ):ℝ) * a) = α := by
        rw [Nat.cast_zero, zero_mul, add_zero, min_eq_right hαβ]
      rw [e, intervalIntegral.integral_same, mul_zero]
      exact rf_Fam_point le_rfl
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
      have h := rf_Fam_append hphys hN2 hpadD ih' (hfam k hk') hα0 (hσα k) (hστ k hk') (hτt.trans htf)
      have hb : (C₀ * Real.exp 2 + 1) * (∫ u in α..(σf k), G u) +
          ∑ e ∈ 𝒞 k, rf_sl_om D H U w a (σf k) (τf k) e (jm k e) ≤
          (C₀ * Real.exp 2 + 1) * ∫ u in α..(τf k), G u := by
        rw [← intervalIntegral.integral_add_adjacent_intervals
          (hGsub α (σf k) hα0 (hσα k) ((hστ k hk').trans hτt)) (hGsub (σf k) (τf k) hσ0 (hστ k hk') hτt), mul_add]
        exact add_le_add le_rfl (hslabQ k hk')
      exact rf_Fam_mono h le_rfl (div_nonneg (mul_nonneg hθ0.le hsW.le) hJ0.le) hU0.le le_rfl hb le_rfl le_rfl
  have hfinal := hchain ns le_rfl
  rw [min_eq_left hnge] at hfinal
  have hQQ : ∫ u in α..β, G u ≤ rf_QQ D H n t B := by
    have e : rf_QQ D H n t B = ∫ u in (0:ℝ)..t, G u := by
      unfold rf_QQ
      refine intervalIntegral.integral_congr fun u _ => ?_
      rw [hGdef, hAdef]
      exact Finset.sum_congr rfl fun i _ => (hQ u i).symm
    rw [e]
    exact intervalIntegral.integral_mono_interval hα0 hαβ hβt (ae_of_all _ hG0) hGI
  refine ⟨B, Cv, by rw [hBdef], by rw [hBdef]; exact hwdef, by rw [hBdef]; exact hsdef, by rw [hBdef]; exact hadef,
    by rw [hBdef]; exact hαdef, by rw [hBdef]; exact hβdef, hBOK, ?_⟩
  have eJr : Jr N false g = J2 N g := rfl
  have ea : B.a = a := by rw [hBdef]
  have eα : B.α = α := by rw [hBdef]
  have eβ : B.β = β := by rw [hBdef]
  rw [ea, eα, eβ, eJr]
  exact rf_Fam_mono hfinal le_rfl (div_nonneg (mul_nonneg hθ0.le hsW.le) hJ0.le) hU0.le le_rfl
    (mul_le_mul_of_nonneg_left hQQ hC.le) le_rfl le_rfl

end ChaosF.Proofs
