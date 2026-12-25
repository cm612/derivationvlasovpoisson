module

public import ChaosF.Section3.Proofs.MxPermC4

/-! # Part F, Section 3: the permanent velocity test, the material derivative of the box bound (FILE MxPermC3, prefix `mxc_`)

* `mxc_DHg_bound` (item (b)): the pair integral of `s² μ ‖DHg‖` is at most `C L^p (k s²/W²)(Qs + Zz)`.
  Its integrability hypothesis is the one of `mxd_IntStmt` (it makes the comparison of the integrals legitimate).
* `mxc_d_point`: the pointwise bound of `DHg` at one time and one particle (from the helpers of MxPermC4). -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology

variable {N : ℕ}

/-- The scale of the velocity weight is below the square of the position scale. -/
lemma mxc_d_hh_le (N : ℕ) (hN : (1 : ℝ) ≤ N) (κ : Cls) : mx_hh N κ ≤ (sc eW N) ^ 2 := by
  have he : mx_ehh κ ≤ 2 * eW := by
    have h1 := (mx_exps κ).2.1
    have h2 : eWr ≤ eW := by unfold eWr eW eta; norm_num [eta]
    linarith
  rw [mx_hh_eq]
  calc sc (mx_ehh κ) N ≤ sc (2 * eW) N := Real.rpow_le_rpow_of_exponent_le hN he
    _ = (sc eW N) ^ 2 := by
      unfold sc
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      ring_nf

/-- The weight `qs` is nonnegative. -/
lemma mxc_d_qs_nonneg {N : ℕ} (x : mx_Par N) (M : ℕ) (hW : 0 < sc eW N) (hvs : 0 ≤ x.vs) (hs2 : 0 ≤ x.s2)
    (hε0 : 0 ≤ x.D.ε) (u : ℝ) (i j : Fin N) : 0 ≤ x.qs M u i j := by
  unfold mx_Par.qs
  have hG : 0 ≤ x.Gam M (x.vr u i j) := (mx_Gam_pos hW hvs M _).le
  have hc : 0 ≤ mx_c (sc eW N) (x.vr u i j) := by unfold mx_c; positivity
  refine mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hs2 hG) (sq_nonneg _)) hc)
    (by linarith [norm_nonneg (x.xr u i j)])) ?_
  split_ifs <;> norm_num

/-- The pointwise bound of the material derivative of `g_*`, for one time `u` outside the exceptional set and one particle `l`. -/
lemma mxc_d_point (ζ : ℝ → ℝ) (T pad Cf cf : ℝ) (m₀ m₁ : ℕ) (K CR CE C₀ : ℝ) (M : ℕ) (Cs : ℝ) (ps : ℕ) :
    ∃ (K1 : ℝ) (p N₀ : ℕ), 0 ≤ K1 ∧ ∀ (f : ℝ → Phase → ℝ) (N : ℕ), N₀ ≤ N → 2 ≤ N →
      ∀ x : mx_Par N, mx_Hyp ζ T pad Cf cf m₀ m₁ K CR CE C₀ f x →
      (∀ u ∈ Icc 0 x.t, ∀ q : Phase, ‖q‖ ≤ (N : ℝ) ^ 6 →
        ∑ j ∈ x.J, (if ‖q.1 - x.X j u‖ ≤ 2 * x.pwv (q.2 - x.V j u) ∧ ‖q.2 - x.V j u‖ ≤ (N : ℝ) ^ 4
          then x.Gam M (q.2 - x.V j u) else 0) ≤ Cs * logScale N ^ ps) →
      ∀ u ∈ Ioo 0 x.t, u ∉ insert x.t (x.J.image x.σ) → ∀ l ∈ x.B u,
        ‖Work.DHg (x.gP M) u (x.D.γ u l).1 (x.D.γ u l).2‖ ≤
          K1 * logScale N ^ p * (∑ j ∈ x.J, x.qs M u l j / (sc eW N) ^ 2 + x.s2 / (x.hh * (sc eW N) ^ 2)) := by
  obtain ⟨CL, pL, hCL, hLg⟩ := mxa_Lg
  obtain ⟨Nh, hhle⟩ := mxa_hh_le
  obtain ⟨Np, hNp⟩ := mxa_pad ζ T pad Cf cf m₀ m₁ K CR CE C₀
  obtain ⟨Ns, hNs⟩ := mxa_speed ζ T pad Cf cf m₀ m₁ K CR CE C₀
  obtain ⟨Nq, hNq⟩ := mxa_prov ζ T pad Cf cf m₀ m₁ K CR CE C₀ 1
  obtain ⟨Nb, hNb⟩ := mxb_hbb_all
  obtain ⟨K0, hK0, hsrc⟩ := mxc_d_src M |CE| (abs_nonneg CE)
  refine ⟨K0 * CL * (|Cs| + 1), pL + ps, max (max Nh Np) (max (max Ns Nq) Nb),
    mul_nonneg (mul_nonneg hK0 hCL) (by positivity), ?_⟩
  intro f N hN hN2 x hx hcount u hu hnu l hl
  obtain ⟨h1, h2, h3, h4, h5⟩ : Nh ≤ N ∧ Np ≤ N ∧ Ns ≤ N ∧ Nq ≤ N ∧ Nb ≤ N := by
    simpa [max_le_iff] using hN
  have hhb : x.hh ≤ 1 := hhle N h1 hN2 x.κ
  obtain ⟨hWp, hW1, hvs, hA0', hbb, hhpos, hε, hs2, hk0, hcard, htle, htpos, hγ⟩ :=
    mxa_std hN2 hx hhb
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hhW : x.hh ≤ (sc eW N) ^ 2 := mxc_d_hh_le N hN1 x.κ
  have hεb : (N : ℝ) ^ (-3 : ℝ) ≤ x.D.ε := by
    have h := hx.data.poly.2.2.1
    norm_num at h ⊢
    exact h
  have hL := hLg N hN2 x.hh x.D.ε hhpos hhb hεb hε
  have hL1' : (1 : ℝ) ≤ 1 + Real.log (1 + 8 * x.hh / x.D.ε) := by
    have : 0 ≤ Real.log (1 + 8 * x.hh / x.D.ε) :=
      Real.log_nonneg (by have : 0 ≤ 8 * x.hh / x.D.ε := by positivity
                          linarith)
    linarith
  have hL1 : (1 : ℝ) ≤ logScale N := mxa_L1 N hN2
  have hLpl : (1 : ℝ) ≤ logScale N ^ pL := one_le_pow₀ hL1
  have hLps : (1 : ℝ) ≤ logScale N ^ ps := one_le_pow₀ hL1
  have hk : ContDiff ℝ (⊤ : ℕ∞) (fun z : Phase => mx_gs x.vs (sc eW N) M x.hh x.A0 x.bb x.D.ε x.s2 z.1 z.2) :=
    mx_gs_contDiff x.vs (sc eW N) M x.hh x.A0 x.bb x.D.ε x.s2 hWp hW1 hvs hA0' hbb hhpos hε
  have hpad := hNp f N h2 hN2 x hx
  have hsrcS := mxa_src_cd hx.ready.data x.D hx.ready.physical hpad.1 x.t hpad.2 x.σ (fun j => hx.sig j) x.J
  have hnu' : u ∉ x.J.image x.σ ∪ x.J.image (fun _ : Fin N => x.t) := by
    intro h
    rcases Finset.mem_union.1 h with h | h
    · exact hnu (Finset.mem_insert_of_mem h)
    · obtain ⟨j, _, hj⟩ := Finset.mem_image.1 h
      exact hnu (Finset.mem_insert.2 (Or.inl hj.symm))
  have hD : Work.DHg (x.gP M) u (x.D.γ u l).1 (x.D.γ u l).2 = _ :=
    mx_fam_DHg hsrcS (fun z : Phase => mx_gs x.vs (sc eW N) M x.hh x.A0 x.bb x.D.ε x.s2 z.1 z.2) hk
      (fun _ => x.t) hu hnu' (x.D.γ u l).1 (x.D.γ u l).2
  have hfilt : x.J.filter (fun j => u < x.t) = x.J := Finset.filter_true_of_mem fun j _ => hu.2
  rw [hD]
  simp only [hfilt]
  -- the bound of one source
  have hj_bd : ∀ j ∈ x.J,
      ‖fderiv ℝ (fun x' => mx_kH (fun z : Phase => mx_gs x.vs (sc eW N) M x.hh x.A0 x.bb x.D.ε x.s2 z.1 z.2)
          x' ((x.D.γ u l).2 - x.V j u)) ((x.D.γ u l).1 - x.X j u)
          ((x.D.γ u l).2 - (if u < x.σ j then (x.D.γ u j).2 else (x.D.bar u j).2)) -
        fderiv ℝ (fun v => mx_kH (fun z : Phase => mx_gs x.vs (sc eW N) M x.hh x.A0 x.bb x.D.ε x.s2 z.1 z.2)
          ((x.D.γ u l).1 - x.X j u) v) ((x.D.γ u l).2 - x.V j u) (E f (x.D.t₀ + u) (x.D.bar u j).1)‖ ≤
        K0 * (CL * logScale N ^ pL) * (x.qs M u l j / (sc eW N) ^ 2 + x.s2 / (x.hh * (sc eW N) ^ 2) *
          (if ‖x.xr u l j‖ ≤ 2 * x.pwv (x.vr u l j) then x.Gam M (x.vr u l j) else 0)) := by
    intro j hj
    have hV' : ‖E f (x.D.t₀ + u) (x.D.bar u j).1‖ ≤ |CE| :=
      (hx.acc_ref j u (Ioo_subset_Icc_self hu)).trans (le_abs_self CE)
    have hpre : ‖x.xr u l j‖ ≤ 2 * mx_pw x.hh x.A0 x.bb (sc eW N) (x.vr u l j) →
        ‖(if u < x.σ j then (x.D.γ u j).2 else (x.D.bar u j).2) - x.V j u‖ ≤ ‖x.vr u l j‖ := fun h => by
      have hq := hNq f N h4 hN2 x hx j hj u hu l hl h
      have he0 : 0 ≤ ‖(if u < x.σ j then (x.D.γ u j).2 else (x.D.bar u j).2) - x.V j u‖ := norm_nonneg _
      have := mul_le_mul_of_nonneg_right hL1' he0
      linarith
    have hsr := hsrc x.vs (sc eW N) x.hh x.A0 x.bb x.D.ε x.s2 (CL * logScale N ^ pL) (x.xr u l j)
      (x.vr u l j) ((if u < x.σ j then (x.D.γ u j).2 else (x.D.bar u j).2) - x.V j u)
      (E f (x.D.t₀ + u) (x.D.bar u j).1) hWp hW1 hvs hA0' hbb hhpos hε hs2 hhW
      (hNb x.κ N h5) hL hV' hpre
    have he : x.vr u l j - ((if u < x.σ j then (x.D.γ u j).2 else (x.D.bar u j).2) - x.V j u) =
        (x.D.γ u l).2 - (if u < x.σ j then (x.D.γ u j).2 else (x.D.bar u j).2) := by
      unfold mx_Par.vr; exact sub_sub_sub_cancel_right _ _ _
    rw [he] at hsr
    refine hsr.trans (le_of_eq ?_)
    have h2c : ∀ a : ℝ, (2 : ℝ) * a = a * 2 := fun a => mul_comm _ _
    simp only [mx_Par.qs, mx_Par.Gam, mx_Par.pwv, h2c]
    by_cases h1 : ‖x.xr u l j‖ ≤ mx_pw x.hh x.A0 x.bb (sc eW N) (x.vr u l j)
    · by_cases h2 : ‖x.xr u l j‖ ≤ mx_pw x.hh x.A0 x.bb (sc eW N) (x.vr u l j) * 2
      · simp only [h1, h2, if_true, if_false, ↓reduceIte]; ring
      · simp only [h1, h2, if_true, if_false, ↓reduceIte]; ring
    · by_cases h2 : ‖x.xr u l j‖ ≤ mx_pw x.hh x.A0 x.bb (sc eW N) (x.vr u l j) * 2
      · simp only [h1, h2, if_true, if_false, ↓reduceIte]; ring
      · simp only [h1, h2, if_true, if_false, ↓reduceIte]; ring
  have hLpos : 0 ≤ logScale N := zero_le_one.trans hL1
  have hLps0 : 0 ≤ logScale N ^ ps := pow_nonneg hLpos _
  have hLp0 : 0 ≤ logScale N ^ pL := pow_nonneg hLpos _
  have hLps1 : (1 : ℝ) ≤ logScale N ^ ps := one_le_pow₀ hL1
  have hA0 : 0 ≤ ∑ j ∈ x.J, x.qs M u l j / (sc eW N) ^ 2 :=
    Finset.sum_nonneg fun j _ => div_nonneg (mxc_d_qs_nonneg x M hWp hvs hs2 hε.le u l j) (sq_nonneg _)
  have hS0 : 0 ≤ x.s2 / (x.hh * (sc eW N) ^ 2) := div_nonneg hs2 (mul_nonneg hhpos.le (sq_nonneg _))
  have hnear := mxa_near x M Cs ps hN2 (hNs f N h3 hN2 x hx) hcount u (Ioo_subset_Icc_self hu)
    (x.D.γ u l) (by simpa using (hγ u (Ioo_subset_Icc_self hu) l))
  have hB : ∑ j ∈ x.J, (if ‖x.xr u l j‖ ≤ 2 * x.pwv (x.vr u l j) then x.Gam M (x.vr u l j) else 0)
      ≤ |Cs| * logScale N ^ ps :=
    hnear.trans (mul_le_mul_of_nonneg_right (le_abs_self Cs) hLps0)
  refine (norm_sum_le_of_le (E := Pos →L[ℝ] Pos →L[ℝ] ℝ) x.J fun j hj => hj_bd j hj).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
  set A := ∑ j ∈ x.J, x.qs M u l j / (sc eW N) ^ 2 with hAd
  set S := x.s2 / (x.hh * (sc eW N) ^ 2) with hSd
  set B := ∑ j ∈ x.J, (if ‖x.xr u l j‖ ≤ 2 * x.pwv (x.vr u l j) then x.Gam M (x.vr u l j) else 0) with hBd
  set c := K0 * (CL * logScale N ^ pL) with hcd
  rw [pow_add]
  have hc0 : 0 ≤ c := mul_nonneg hK0 (mul_nonneg hCL hLp0)
  have hS : S * B ≤ S * (|Cs| * logScale N ^ ps) := mul_le_mul_of_nonneg_left hB hS0
  have hinner : A + S * B ≤ (|Cs| + 1) * logScale N ^ ps * (A + S) := by
    nlinarith [mul_nonneg (abs_nonneg Cs) (mul_nonneg hLps0 hA0), mul_nonneg hLps0 hS0,
      le_mul_of_one_le_left hA0 hLps1, mul_nonneg (abs_nonneg Cs) (mul_nonneg hLps0 hS0)]
  calc c * (A + S * B) ≤ c * ((|Cs| + 1) * logScale N ^ ps * (A + S)) := mul_le_mul_of_nonneg_left hinner hc0
    _ = K0 * CL * (|Cs| + 1) * (logScale N ^ pL * logScale N ^ ps) * (A + S) := by rw [hcd]; ring

/-- A term `s m D` with `0 ≤ m ≤ 1` and `0 ≤ D ≤ P` is at most `s P`. -/
lemma mxc_d_term (s m D P : ℝ) (hs : 0 ≤ s) (hm0 : 0 ≤ m) (hm : m ≤ 1) (hD0 : 0 ≤ D) (hD : D ≤ P) :
    s * m * D ≤ s * P := by
  have h1 : m * D ≤ P := (mul_le_mul_of_nonneg_right hm hD0).trans (by rw [one_mul]; exact hD)
  calc s * m * D = s * (m * D) := by ring
    _ ≤ s * P := mul_le_mul_of_nonneg_left h1 hs

lemma mxc_d_mu_le (r : ℝ) (hr : 0 ≤ r) : 0 ≤ Sparse.mu r ∧ Sparse.mu r ≤ 1 := by
  unfold Sparse.mu
  exact ⟨inv_nonneg.2 (by linarith), inv_le_one_of_one_le₀ (by linarith)⟩

theorem mxc_DHg_bound (ζ : ℝ → ℝ) (T pad Cf cf : ℝ) (m₀ m₁ : ℕ) (K CR CE C₀ : ℝ) (M : ℕ) (Cs : ℝ) (ps : ℕ) :
    ∃ (C : ℝ) (p : ℕ) (N₀ : ℕ), 0 ≤ C ∧ ∀ (f : ℝ → Phase → ℝ) (N : ℕ), N₀ ≤ N → 2 ≤ N →
      ∀ x : mx_Par N, mx_Hyp ζ T pad Cf cf m₀ m₁ K CR CE C₀ f x →
      (∀ u ∈ Icc 0 x.t, ∀ q : Phase, ‖q‖ ≤ (N : ℝ) ^ 6 →
        ∑ j ∈ x.J, (if ‖q.1 - x.X j u‖ ≤ 2 * x.pwv (q.2 - x.V j u) ∧ ‖q.2 - x.V j u‖ ≤ (N : ℝ) ^ 4
          then x.Gam M (q.2 - x.V j u) else 0) ≤ Cs * logScale N ^ ps) →
      (∀ j ∈ x.J, IntervalIntegrable (fun u => ∑ i ∈ x.B u, x.qs M u i j) volume 0 x.t) →
      (∫ u in (0 : ℝ)..x.t, ∑ i ∈ Sparse.members x.A (x.H.entry x.D) u,
          ∑ l ∈ (Sparse.members x.A (x.H.entry x.D) u).filter (fun l => i < l),
            x.s2 * Sparse.mu (‖(x.D.γ u i).1 - (x.D.γ u l).1‖ / x.D.ε) *
              ‖Work.DHg (x.gP M) u (x.D.γ u l).1 (x.D.γ u l).2‖)
        ≤ C * logScale N ^ p * (x.D.k * x.s2 / (sc eW N) ^ 2) * (x.Qs M + x.Zz) := by
  obtain ⟨K1, p, N₀, hK1, hmain⟩ := mxc_d_point ζ T pad Cf cf m₀ m₁ K CR CE C₀ M Cs ps
  obtain ⟨Nh, hhle⟩ := mxa_hh_le
  refine ⟨2 * K1, p, max N₀ Nh, by linarith, ?_⟩
  intro f N hN hN2 x hx hcount hint
  have hN0 : N₀ ≤ N := (max_le_iff.1 hN).1
  have hNh : Nh ≤ N := (max_le_iff.1 hN).2
  have hhb : x.hh ≤ 1 := hhle N hNh hN2 x.κ
  obtain ⟨hWp, hW1, hvs, hA0, hbb, hhpos, hε, hs2, hk0, hcard, htle, htpos, hγ⟩ :=
    mxa_std hN2 hx hhb
  have hL1 : (1 : ℝ) ≤ logScale N := mxa_L1 N hN2
  have hLpos : 0 ≤ logScale N := zero_le_one.trans hL1
  have hpt := hmain f N hN0 hN2 x hx hcount
  have hqs0 : ∀ u i j, 0 ≤ x.qs M u i j := fun u i j => mxc_d_qs_nonneg x M hWp hvs hs2 hε.le u i j
  have hS0 : 0 ≤ x.s2 / (x.hh * (sc eW N) ^ 2) := div_nonneg hs2 (mul_nonneg hhpos.le (sq_nonneg _))
  have hQ : ∀ u, 0 ≤ x.Sm (x.qs M) u := fun u =>
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hqs0 u i j
  have hSm_int : IntervalIntegrable (fun u => x.Sm (x.qs M) u) volume 0 x.t := by
    have hfun : (fun u => x.Sm (x.qs M) u) = fun u => ∑ j ∈ x.J, ∑ i ∈ x.B u, x.qs M u i j :=
      funext fun u => Finset.sum_comm
    rw [hfun]
    have hsum := IntervalIntegrable.sum x.J (fun j hj => hint j hj)
    convert hsum using 1
    funext u
    simp [Finset.sum_apply]
  have hpw : ∀ u ∈ Ioo 0 x.t, u ∉ insert x.t (x.J.image x.σ) →
      (∑ i ∈ Sparse.members x.A (x.H.entry x.D) u,
          ∑ l ∈ (Sparse.members x.A (x.H.entry x.D) u).filter (fun l => i < l),
            x.s2 * Sparse.mu (‖(x.D.γ u i).1 - (x.D.γ u l).1‖ / x.D.ε) *
              ‖Work.DHg (x.gP M) u (x.D.γ u l).1 (x.D.γ u l).2‖)
        ≤ K1 * logScale N ^ p * (x.D.k * x.s2 / (sc eW N) ^ 2) * (x.Sm (x.qs M) u + x.D.k * x.s2 / x.hh) := by
    intro u hu hnu
    have hBnd : ∀ l, 0 ≤ x.s2 * (K1 * logScale N ^ p * (∑ j ∈ x.J, x.qs M u l j / (sc eW N) ^ 2
        + x.s2 / (x.hh * (sc eW N) ^ 2))) := fun l =>
      mul_nonneg hs2 (mul_nonneg (mul_nonneg hK1 (pow_nonneg hLpos _))
        (add_nonneg (Finset.sum_nonneg fun j _ => div_nonneg (hqs0 u l j) (sq_nonneg _)) hS0))
    have hterm : ∀ i ∈ x.B u, ∀ l ∈ (x.B u).filter (fun l => i < l),
        x.s2 * Sparse.mu (‖(x.D.γ u i).1 - (x.D.γ u l).1‖ / x.D.ε) *
            ‖Work.DHg (x.gP M) u (x.D.γ u l).1 (x.D.γ u l).2‖
          ≤ x.s2 * (K1 * logScale N ^ p * (∑ j ∈ x.J, x.qs M u l j / (sc eW N) ^ 2
              + x.s2 / (x.hh * (sc eW N) ^ 2))) := by
      intro i _ l hl
      have hmu := mxc_d_mu_le _ (div_nonneg (norm_nonneg ((x.D.γ u i).1 - (x.D.γ u l).1)) hε.le)
      exact mxc_d_term _ _ _ _ hs2 hmu.1 hmu.2 (norm_nonneg (Work.DHg (x.gP M) u (x.D.γ u l).1 (x.D.γ u l).2))
        (hpt u hu hnu l (Finset.mem_filter.1 hl).1)
    have hBA : x.B u ⊆ x.A := Finset.filter_subset _ _
    have hcardR : ((x.B u).card : ℝ) ≤ x.D.k :=
      le_trans (by exact_mod_cast Finset.card_le_card hBA) hcard
    have hHeq : ∑ l ∈ x.B u, x.s2 * (K1 * logScale N ^ p * (∑ j ∈ x.J, x.qs M u l j / (sc eW N) ^ 2
        + x.s2 / (x.hh * (sc eW N) ^ 2)))
        = x.s2 * (K1 * logScale N ^ p) * (x.Sm (x.qs M) u / (sc eW N) ^ 2
            + (x.B u).card * (x.s2 / (x.hh * (sc eW N) ^ 2))) := by
      simp only [mx_Par.Sm, Finset.sum_div, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
        nsmul_eq_mul]
      ring
    have hHnn : 0 ≤ ∑ l ∈ x.B u, x.s2 * (K1 * logScale N ^ p * (∑ j ∈ x.J, x.qs M u l j / (sc eW N) ^ 2
        + x.s2 / (x.hh * (sc eW N) ^ 2))) := Finset.sum_nonneg fun l _ => hBnd l
    have hPs2 : 0 ≤ x.s2 * (K1 * logScale N ^ p) := mul_nonneg hs2 (mul_nonneg hK1 (pow_nonneg hLpos _))
    calc _ ≤ ∑ i ∈ x.B u, ∑ l ∈ x.B u, x.s2 * (K1 * logScale N ^ p * (∑ j ∈ x.J, x.qs M u l j / (sc eW N) ^ 2
          + x.s2 / (x.hh * (sc eW N) ^ 2))) :=
        Finset.sum_le_sum fun i hi => (Finset.sum_le_sum fun l hl => hterm i hi l hl).trans
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun l _ _ => hBnd l)
      _ = (x.B u).card * ∑ l ∈ x.B u, x.s2 * (K1 * logScale N ^ p * (∑ j ∈ x.J, x.qs M u l j / (sc eW N) ^ 2
          + x.s2 / (x.hh * (sc eW N) ^ 2))) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ x.D.k * ∑ l ∈ x.B u, x.s2 * (K1 * logScale N ^ p * (∑ j ∈ x.J, x.qs M u l j / (sc eW N) ^ 2
          + x.s2 / (x.hh * (sc eW N) ^ 2))) := mul_le_mul_of_nonneg_right hcardR hHnn
      _ = x.D.k * (x.s2 * (K1 * logScale N ^ p) * (x.Sm (x.qs M) u / (sc eW N) ^ 2
            + (x.B u).card * (x.s2 / (x.hh * (sc eW N) ^ 2)))) := by rw [hHeq]
      _ ≤ x.D.k * (x.s2 * (K1 * logScale N ^ p) * (x.Sm (x.qs M) u / (sc eW N) ^ 2
            + x.D.k * (x.s2 / (x.hh * (sc eW N) ^ 2)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (by have := mul_le_mul_of_nonneg_right hcardR hS0; linarith) hPs2) hk0
      _ = K1 * logScale N ^ p * (x.D.k * x.s2 / (sc eW N) ^ 2) * (x.Sm (x.qs M) u + x.D.k * x.s2 / x.hh) := by
        field_simp
  have hG_int : IntervalIntegrable (fun u => K1 * logScale N ^ p * (x.D.k * x.s2 / (sc eW N) ^ 2)
      * (x.Sm (x.qs M) u + x.D.k * x.s2 / x.hh)) volume 0 x.t :=
    (hSm_int.add intervalIntegrable_const).const_mul _
  have hQnn : 0 ≤ x.Qs M := intervalIntegral.integral_nonneg htpos.le (fun u _ => hQ u)
  have hZ : x.Zz = sc eH N * (x.D.k * x.s2 / x.hh) := by unfold mx_Par.Zz; ring
  have hX : 0 ≤ x.D.k * x.s2 / x.hh := div_nonneg (mul_nonneg hk0 hs2) hhpos.le
  have hZnn : 0 ≤ x.Zz := by
    rw [hZ]; exact mul_nonneg (by unfold sc; positivity) hX
  have htX : x.t * (x.D.k * x.s2 / x.hh) ≤ 2 * x.Zz := by
    rw [hZ]
    calc x.t * (x.D.k * x.s2 / x.hh) ≤ (2 * sc eH N) * (x.D.k * x.s2 / x.hh) :=
          mul_le_mul_of_nonneg_right htle hX
      _ = 2 * (sc eH N * (x.D.k * x.s2 / x.hh)) := by ring
  have hc0 : 0 ≤ K1 * logScale N ^ p * (x.D.k * x.s2 / (sc eW N) ^ 2) :=
    mul_nonneg (mul_nonneg hK1 (pow_nonneg hLpos _)) (div_nonneg (mul_nonneg hk0 hs2) (sq_nonneg _))
  by_cases hFi : IntervalIntegrable (fun u => ∑ i ∈ Sparse.members x.A (x.H.entry x.D) u,
      ∑ l ∈ (Sparse.members x.A (x.H.entry x.D) u).filter (fun l => i < l),
        x.s2 * Sparse.mu (‖(x.D.γ u i).1 - (x.D.γ u l).1‖ / x.D.ε) *
          ‖Work.DHg (x.gP M) u (x.D.γ u l).1 (x.D.γ u l).2‖) volume 0 x.t
  · have hae : ∀ᵐ u ∂(volume.restrict (Icc (0 : ℝ) x.t)), (∑ i ∈ Sparse.members x.A (x.H.entry x.D) u,
        ∑ l ∈ (Sparse.members x.A (x.H.entry x.D) u).filter (fun l => i < l),
          x.s2 * Sparse.mu (‖(x.D.γ u i).1 - (x.D.γ u l).1‖ / x.D.ε) *
            ‖Work.DHg (x.gP M) u (x.D.γ u l).1 (x.D.γ u l).2‖)
        ≤ K1 * logScale N ^ p * (x.D.k * x.s2 / (sc eW N) ^ 2) * (x.Sm (x.qs M) u + x.D.k * x.s2 / x.hh) := by
      have hS : ∀ᵐ u ∂(volume : Measure ℝ), u ∉ (insert 0 (insert x.t (x.J.image x.σ)) : Finset ℝ) :=
        measure_eq_zero_iff_ae_notMem.1 ((Finset.finite_toSet _).measure_zero volume)
      filter_upwards [ae_restrict_of_ae hS, self_mem_ae_restrict measurableSet_Icc] with u hu hu'
      have hu0 : u ≠ 0 := fun h => hu (by simp [h])
      have hut : u ≠ x.t := fun h => hu (by simp [h])
      have huσ : u ∉ x.J.image x.σ := fun h => hu (by simp [h])
      have hIoo : u ∈ Ioo 0 x.t := ⟨lt_of_le_of_ne hu'.1 (Ne.symm hu0), lt_of_le_of_ne hu'.2 hut⟩
      have hnu : u ∉ insert x.t (x.J.image x.σ) := by
        intro h
        rcases Finset.mem_insert.1 h with h | h
        · exact hut h
        · exact huσ h
      exact hpw u hIoo hnu
    have hmono := intervalIntegral.integral_mono_ae_restrict htpos.le hFi hG_int hae
    have hGint : ∫ u in (0 : ℝ)..x.t, K1 * logScale N ^ p * (x.D.k * x.s2 / (sc eW N) ^ 2)
        * (x.Sm (x.qs M) u + x.D.k * x.s2 / x.hh)
        = K1 * logScale N ^ p * (x.D.k * x.s2 / (sc eW N) ^ 2) * (x.Qs M + x.t * (x.D.k * x.s2 / x.hh)) := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hSm_int intervalIntegrable_const,
        intervalIntegral.integral_const]
      simp only [sub_zero, smul_eq_mul]
      rfl
    calc _ ≤ ∫ u in (0 : ℝ)..x.t, K1 * logScale N ^ p * (x.D.k * x.s2 / (sc eW N) ^ 2)
          * (x.Sm (x.qs M) u + x.D.k * x.s2 / x.hh) := hmono
      _ = K1 * logScale N ^ p * (x.D.k * x.s2 / (sc eW N) ^ 2) * (x.Qs M + x.t * (x.D.k * x.s2 / x.hh)) := hGint
      _ ≤ K1 * logScale N ^ p * (x.D.k * x.s2 / (sc eW N) ^ 2) * (2 * x.Qs M + 2 * x.Zz) :=
          mul_le_mul_of_nonneg_left (by linarith) hc0
      _ = 2 * K1 * logScale N ^ p * (x.D.k * x.s2 / (sc eW N) ^ 2) * (x.Qs M + x.Zz) := by ring
  · rw [intervalIntegral.integral_undef hFi]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (pow_nonneg hLpos _))
      (div_nonneg (mul_nonneg hk0 hs2) (sq_nonneg _))) (add_nonneg hQnn hZnn)

end ChaosF.Proofs
