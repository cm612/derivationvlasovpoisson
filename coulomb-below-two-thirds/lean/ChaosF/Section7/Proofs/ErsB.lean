module

public import ChaosF.Section7.Proofs.ErsA
public import ChaosF.Section7.Proofs.PthOmittedThird
public import ChaosF.Section7.Proofs.PthOmittedStep
public import ChaosF.Section7.Proofs.PthPathDiff
public import ChaosF.Section7.Proofs.PthInnerGain
public import ChaosF.Section6.Proofs.PairCapScales

/-! # `sg:error` (L8450-8875) from the step error against `\hat J` and the tests -/

@[expose] public section

namespace ChaosF.Proofs

open Classical S6 S7 Set

variable {N : ℕ} {F : Pred} {L : Restart N} {Z : ℝ → Config N} {U : Fin N → ℝ → Pos}
  {κ K c' Λ Λ₁ c d M A c₀ Λ₀ : ℝ} {S₀ S : Finset (Fin N)} {χ : ℝ → ℝ} {m₁ : ℕ}

/-- One restart: the four tests of both arrays and the sums with the omitted sources give the
small sum of the propagated errors. -/
theorem ers_small_sum (hN : 2 ≤ N) (ht : L.I.InTime F.E.T) (hh : 0 < L.I.h) (hOuter : L.Outer)
    (h : PathData F L Z U χ κ c₀ c Λ₀ Λ Λ₁ m₁ S₀ S) (hM : 0 ≤ M)
    (hΛ₁ : 0 ≤ Λ₁)
    (hdev : ∀ b, DevBound F L b (Z (L.I.from' b)) Λ S₀ (pth_prop_sl F L Z S₀))
    (herr : ∀ i ∈ S, ∀ b, err F L Z U i ≤
      M * (ers_A F L Z χ b Λ S₀ i + pth_prop_miss F L Z χ S₀ i))
    (R : Fin N → Fin N → Prop) (hRsym : ∀ i j, R i j → R j i)
    (hRdir : ∀ i j, R i j → ∀ b, scRdir N ≤ L.I.pr F.E b (Z (L.I.from' b) i) (Z (L.I.from' b) j))
    (b : Bool) (z : ℝ) (hz : z ∈ Icc (F.E.ε N) (scRho N))
    (htw : ∀ i k, Tw F L b (Z (L.I.from' b)) (Icc L.I.b L.T') i k ≤ pth_prop_T F L Z b i k)
    (hmiss : L.ℓ * pth_total S R (fun i j => pth_W F L Z U κ b z i j *
      (pth_prop_miss F L Z χ S₀ i + pth_prop_miss F L Z χ S₀ j)) ≤ tiny L d)
    (hthird : scTau N * pth_total S R (fun i j => pth_W F L Z U κ b z i j *
      ∑ k ∈ (S.erase i).erase j, pth_prop_T F L Z b i k * pth_prop_miss F L Z χ S₀ k) ≤ tiny L d) :
    pth_total S R (fun i j => pth_W F L Z U κ b z i j *
      (L.ℓ ^ 2 / scTau N * ∑ k ∈ (S.erase i).erase j,
        (Tw F L b (Z (L.I.from' b)) (Icc L.I.b L.T') i k * (err F L Z U i + err F L Z U k) +
          Tw F L b (Z (L.I.from' b)) (Icc L.I.b L.T') j k * (err F L Z U j + err F L Z U k)))) ≤
      M * (10 * tiny L c + 2 * (Λ₁ + 1) * tiny L d) := by
  have hτ : 0 < scTau N := Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < N by omega)) _
  have hℓ : L.ℓ = scTau N := hOuter.2.2.1
  have hab := ht.order
  have htests := h.tests b
  have hm := pth_prop_miss_nonneg F L Z χ S₀ hab
  let W := pth_W F L Z U κ b z
  let t := Tw F L b (Z (L.I.from' b)) (Icc L.I.b L.T')
  let e := err F L Z U
  let m := pth_prop_miss F L Z χ S₀
  let A := ers_A F L Z χ b Λ S₀
  have hW (i j) : 0 ≤ W i j := ers_W_nonneg b z hN hz.1 i j
  have ht0 (i k) : 0 ≤ t i k := ers_t_nonneg b _ hN i k
  let Y := fun i j => W i j * ∑ k ∈ (S.erase i).erase j, t i k * (e i + e k)
  have hsplit : pth_total S R (fun i j => W i j * (L.ℓ ^ 2 / scTau N *
      ∑ k ∈ (S.erase i).erase j, (t i k * (e i + e k) + t j k * (e j + e k)))) =
      scTau N * (2 * pth_total S R Y) := by
    have h1 : ∀ i j, W i j * (L.ℓ ^ 2 / scTau N *
        ∑ k ∈ (S.erase i).erase j, (t i k * (e i + e k) + t j k * (e j + e k))) =
        scTau N * (Y i j + Y j i) := by
      intro i j
      have hs : L.ℓ ^ 2 / scTau N = scTau N := by
        rw [hℓ, sq, mul_div_assoc, div_self hτ.ne', mul_one]
      have hji : (S.erase j).erase i = (S.erase i).erase j := Finset.erase_right_comm
      simp only [Y]
      rw [hs, show W j i = W i j from pth_prop_weight_symm F L Z U κ z b j i, hji,
        Finset.sum_add_distrib]
      ring
    simp only [h1]
    rw [pth_total_mul, two_mul]
    have hsw := pth_prop_swap S R hRsym Y
    congr 1
    conv_rhs => arg 2; rw [← hsw]
    simp only [pth_total, Finset.sum_add_distrib]
  have hrow : ∀ i ∈ S, ∀ j, ∑ k ∈ (S.erase i).erase j, t i k ≤ Λ₁ := by
    intro i hi j
    refine le_trans ?_ (htests.tubes.row i hi)
    refine (Finset.sum_le_sum fun k _ => htw i k).trans
      (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun k _ _ => pth_prop_T_nonneg F L Z b i k)
    exact (Finset.erase_subset _ _).trans (Finset.erase_subset_erase _ (Finset.subset_univ _))
  have hY : pth_total S R Y ≤ M * (ers_sum F L Z U κ b z S R (fun i _ k => A i + A k) +
      Λ₁ * pth_total S R (fun i j => W i j * m i) +
      pth_total S R (fun i j => W i j *
        ∑ k ∈ (S.erase i).erase j, pth_prop_T F L Z b i k * m k)) := by
    have hpt : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → R i j → Y i j ≤
        M * (W i j * (∑ k ∈ (S.erase i).erase j, t i k * (A i + A k)) +
          Λ₁ * (W i j * m i) +
          W i j * ∑ k ∈ (S.erase i).erase j, pth_prop_T F L Z b i k * m k) := by
      intro i hi j _ _ _
      have hsum : ∑ k ∈ (S.erase i).erase j, t i k * (e i + e k) ≤
          M * ((∑ k ∈ (S.erase i).erase j, t i k * (A i + A k)) + Λ₁ * m i +
            ∑ k ∈ (S.erase i).erase j, pth_prop_T F L Z b i k * m k) := by
        have h1 : ∑ k ∈ (S.erase i).erase j, t i k * (e i + e k) ≤
            ∑ k ∈ (S.erase i).erase j, M * (t i k * (A i + A k) + t i k * m i + t i k * m k) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk' := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).2
          refine (mul_le_mul_of_nonneg_left (add_le_add (herr i hi b) (herr k hk' b))
            (ht0 i k)).trans_eq ?_
          simp only [A, m]
          ring
        refine h1.trans ?_
        rw [← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ hM
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul]
        exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right (hrow i hi j) (hm i)))
          (Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (htw i k) (hm k))
      refine (mul_le_mul_of_nonneg_left hsum (hW i j)).trans_eq ?_
      ring
    refine (pth_total_mono S R _ _ hpt).trans_eq ?_
    rw [pth_total_mul]
    congr 1
    rw [← pth_total_mul]
    simp only [ers_sum, pth_total, Finset.sum_add_distrib, W, t]
  have hA : scTau N * ers_sum F L Z U κ b z S R (fun i _ k => A i + A k) ≤ 5 * tiny L c :=
    ers_out b z hN hz ht hh (h.out hOuter b) htests.sub (hdev b) R
      (fun i j hr => hRdir i j hr b)
  have hB : scTau N * pth_total S R (fun i j => W i j * m i) ≤ tiny L d := by
    refine le_trans ?_ (hℓ ▸ hmiss)
    refine mul_le_mul_of_nonneg_left (pth_total_mono S R _ _ fun i _ j _ _ _ => ?_) hτ.le
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hm j)) (hW i j)
  change pth_total S R (fun i j => W i j * (L.ℓ ^ 2 / scTau N *
      ∑ k ∈ (S.erase i).erase j, (t i k * (e i + e k) + t j k * (e j + e k)))) ≤ _
  rw [hsplit]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hY (by norm_num : (0:ℝ) ≤ 2))
    hτ.le).trans ?_
  have hsum := add_le_add (add_le_add hA (mul_le_mul_of_nonneg_left hB hΛ₁)) hthird
  refine le_trans (le_of_eq (b := 2 * M * (scTau N * ers_sum F L Z U κ b z S R (fun i _ k => A i + A k) +
      Λ₁ * (scTau N * pth_total S R (fun i j => W i j * m i)) +
      scTau N * pth_total S R (fun i j => W i j *
        ∑ k ∈ (S.erase i).erase j, pth_prop_T F L Z b i k * m k))) (by ring)) ?_
  refine (mul_le_mul_of_nonneg_left hsum (by positivity : (0:ℝ) ≤ 2 * M)).trans_eq ?_
  ring

/-- `sg:error` (L8450-8875): from the step error against `\hat J` and the tests. -/
theorem ers_err_sum (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (χ : ℝ → ℝ)
    (hP : P.Ok) (hχ : RadialCutoff χ)
    (hhat : AlongList P Bs T pad Cf cf χ fun {N} F L Z U Λ₂ S₀ S => L.Outer →
    ∀ (Zh : Config N) (ξ : Fin N → Pos), (∀ l, ‖ξ l‖ ≤ 1) → Z L.I.a = shift Zh ξ → U = Uhat F L χ Zh (Z L.I.a) → ∀ i ∈ S, ∀ back, let Zs := Z (L.I.from' back)
      err F L Z U i ≤ Λ₂ * (max 0 (‖jimp F L χ (L.I.from' back) Zs i‖ - T0 L) + Drow F L back Zs i + L.I.h * scRf N + ∑ l ∈ (S₀.erase i).filter (fun l => L.I.pr F.E back (Zs i) (Zs l) ≤ Λ₂ * rr L), bn F L back Zs S₀ i l +
        matT F L back Zs (rr L) S₀ (dvv F L Z) i + ∑ back' : Bool, L.I.miss F.E Z (outForce χ F.E.ζ (F.E.ε N) L.I.d) back' S₀ i)) :
    AlongPath P Bs T pad Cf cf χ fun {N} F L Z U κ K c' Λ₂ c S₀ S => L.Outer →
    ∀ (Zh : Config N) (ξ : Fin N → Pos), (∀ l, ‖ξ l‖ ≤ 1) → Z L.I.a = shift Zh ξ → U = Uhat F L χ Zh (Z L.I.a) →
      SmallUpTo F L Z U κ K c' Λ₂ c S fun back _ i j => L.ℓ ^ 2 / scTau N * ∑ k ∈ (S.erase i).erase j,
        (Tw F L back (Z (L.I.from' back)) (Icc L.I.b L.T') i k * (err F L Z U i + err F L Z U k) + Tw F L back (Z (L.I.from' back)) (Icc L.I.b L.T') j k * (err F L Z U j + err F L Z U k)) := by
  intro c₀ Cl ml m₁ hc₀
  have h₁ : AlongPath P Bs T pad Cf cf χ (pth_prop_endpoint χ) := by
    have hmiss := pth_omitted_miss P Bs T pad Cf cf χ hP hχ
    unfold pth_prop_endpoint pth_prop_miss
    simpa only [Finset.sum_add_distrib] using hmiss
  have h₂ : AlongPath P Bs T pad Cf cf χ (pth_prop_middle χ) :=
    pth_omitted_third P Bs T pad Cf cf χ hP hχ
  obtain ⟨H, hH, mH, NH, hH'⟩ := hhat c₀ Cl ml m₁ hc₀
  obtain ⟨C, hC, m, NC, hC'⟩ := pth_refined_strong P Bs T pad Cf cf χ hP hχ c₀ Cl ml m₁ hc₀
  obtain ⟨K₀, c₂, hc₂, hk⟩ := pth_compare_join h₁ h₂ c₀ Cl ml m₁ hc₀
  refine ⟨max K₀ 1, c₂, hc₂, ?_⟩
  intro K hK c' hc'
  obtain ⟨κ₀, Ct₀, mt₀, ht⟩ := hk K ((le_max_left _ _).trans hK) c' hc'
  refine ⟨κ₀, max Ct₀ (max C H), max mt₀ (max m mH), ?_⟩
  intro κ hκ Ct hCt mt hmt c₁ C₁ m₂ hc₁
  obtain ⟨A, a, hA, ha, r, Nr, hA'⟩ := ht κ hκ Ct ((le_max_left _ _).trans hCt)
    mt ((le_max_left _ _).trans hmt) c₁ C₁ m₂ hc₁
  let D := max 1 C₁
  let e := min c₁ a / 2
  have he : 0 < e := half_pos (lt_min hc₁ ha)
  obtain ⟨Ne, habs⟩ := pth_inner_absorb (H * (10 + 2 * (D + 1))) (mH + m₂) he
  obtain ⟨Nd, hsmall⟩ := cap_small_power e (1/2) he (by norm_num)
  refine ⟨2 * A, e / 2, by positivity, half_pos he, r, NH + NC + Nr + Ne + Nd, ?_⟩
  intro F N L Z U S₀ S hN hF h hOuter Zh ξ hξ hZ hU
  have hn := (hF false).two
  have hn₀ : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hl := st_logScale_one hn
  have hl₀ := zero_le_one.trans hl
  have hp : F.P.Ok := by rw [(hF false).prof]; exact hP
  have ht' : L.I.InTime F.E.T :=
    ⟨(hF false).ok.start.trans h.ok.start, h.ok.order,
      h.ok.suffix.trans (h.ok.stop.trans (hF false).ok.stop), h.ok.len⟩
  obtain ⟨hh, hℓ, _, _⟩ := pth_regular_flow_scales hn L h.ok.level
  have h2 : 2 ≤ (N:ℝ) ^ e := by
    have hx := hsmall N (by omega)
    rw [Real.rpow_neg hn₀.le, inv_le_comm₀ (by positivity) (by norm_num)] at hx
    simpa using hx
  have ho := hA' F N L Z U S₀ S (by omega) hF h
  have hea : 2 * e ≤ a := by
    have := min_le_right c₁ a
    simp only [e]
    linarith
  obtain ⟨Q, hQ, hcheap, hterms⟩ :=
    pth_prop_exclude hp h.ok hn hh.le (hh.le.trans hℓ) h2 hea ho
  have hC0 : 0 ≤ Ct * logScale N ^ mt := mul_nonneg
    (hC.le.trans ((le_max_left C H).trans ((le_max_right _ _).trans hCt))) (pow_nonneg hl₀ _)
  have hCΛ : C * logScale N ^ m ≤ Ct * logScale N ^ mt :=
    mul_le_mul ((le_max_left C H).trans ((le_max_right _ _).trans hCt))
      (pow_le_pow_right₀ hl ((le_max_left m mH).trans ((le_max_right _ _).trans hmt)))
      (by positivity)
      (hC.le.trans ((le_max_left C H).trans ((le_max_right _ _).trans hCt)))
  have hHΛ : H * logScale N ^ mH ≤ Ct * logScale N ^ mt :=
    mul_le_mul ((le_max_right C H).trans ((le_max_right _ _).trans hCt))
      (pow_le_pow_right₀ hl ((le_max_right m mH).trans ((le_max_right _ _).trans hmt)))
      (by positivity)
      (hH.le.trans ((le_max_right C H).trans ((le_max_right _ _).trans hCt)))
  have href := hC' F N L Z U S₀ S κ c₁ (Ct * logScale N ^ mt) (C₁ * logScale N ^ m₂)
    hc₁ (by omega) hF h
  have hdev : ∀ b, DevBound F L b (Z (L.I.from' b)) (Ct * logScale N ^ mt) S₀
      (pth_prop_sl F L Z S₀) := by
    intro b
    have hs := (href b).1
    refine ⟨hs.nonneg, hs.square.trans (mul_le_mul_of_nonneg_right hCΛ hh.le), ?_⟩
    intro i hi₀
    have hB := pth_prop_bn_nonneg F L b (Z (L.I.from' b)) S₀ ht' hh hn i
    refine (hs.edges i hi₀).trans (mul_le_mul_of_nonneg_right hCΛ
      (add_nonneg (mul_nonneg hh.le (add_nonneg hh.le ?_)) (Finset.sum_nonneg fun j _ => hB j)))
    unfold a0 scD likelihoodScale charge
    positivity
  have hM : 0 ≤ H * logScale N ^ mH := mul_nonneg hH.le (pow_nonneg hl₀ _)
  have herr : ∀ i ∈ S, ∀ b, err F L Z U i ≤ H * logScale N ^ mH *
      (ers_A F L Z χ b (Ct * logScale N ^ mt) S₀ i + pth_prop_miss F L Z χ S₀ i) := by
    intro i hi b
    have hx := hH' F N L Z U S₀ S κ c₁ (Ct * logScale N ^ mt) (C₁ * logScale N ^ m₂)
      hc₁ (by omega) hF h hOuter Zh ξ hξ hZ hU i hi b
    refine hx.trans (mul_le_mul_of_nonneg_left ?_ hM)
    unfold ers_A ers_tail ers_near ers_mat pth_prop_miss
    have hi₀ := (h.tests b).sub hi
    have hmat : matT F L b (Z (L.I.from' b)) (rr L) S₀ (dvv F L Z) i =
        matT F L b (Z (L.I.from' b)) (rr L) S₀ (pth_prop_sl F L Z S₀) i := by
      unfold matT
      congr 2
      · exact (ite_eq_left hi₀).symm
      · exact Finset.sum_congr rfl fun j hj => by
          simp only [pth_prop_sl, hi₀, Finset.mem_of_mem_erase hj, ite_true]
    rw [hmat]
    refine add_le_add (add_le_add (add_le_add le_rfl ?_) le_rfl) le_rfl
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun l _ _ =>
      pth_prop_bn_nonneg F L b _ S₀ ht' hh hn _ _
    intro l hl'
    rw [Finset.mem_filter] at hl' ⊢
    exact ⟨hl'.1, hl'.2.trans (mul_le_mul_of_nonneg_right hHΛ (ers_rr_nonneg hh.le))⟩
  have htiny : tiny L e ≤ tiny L (e / 2) := pth_tiny_mono hn hh.le (by linarith)
  refine ⟨Q, hQ, ?_, ?_⟩
  · intro b
    exact (hcheap b).trans (add_le_add (le_of_eq (by ring)) htiny)
  intro b z hz
  have hR (i j) (hr : Kept F L Z K c' S Q i j) : Kept F L Z K c' S Q j i := by
    have hji := pth_compare_symm F L Z S K c' i j ⟨id, hr.2⟩
    exact ⟨fun hq => hr.1 (hQ j i hq), hji.2⟩
  have hdir (i j) (hr : Kept F L Z K c' S Q i j) (b : Bool) :
      scRdir N ≤ L.I.pr F.E b (Z (L.I.from' b) i) (Z (L.I.from' b) j) :=
    (le_mul_of_one_le_left (show 0 ≤ scRdir N by unfold scRdir scRf powScale; positivity)
      ((le_max_right _ _).trans hK)).trans (hr.2.2.direct b)
  have htw (i k) : Tw F L b (Z (L.I.from' b)) (Icc L.I.b L.T') i k ≤ pth_prop_T F L Z b i k :=
    (pth_inner_tw F L _ (Z (L.I.from' b)) P Bs T pad Cf cf hn (hF b) hP
      (h.ok.start.trans h.ok.order) h.ok.stop i k).2.1
  have hC₁ : C₁ * logScale N ^ m₂ ≤ D * logScale N ^ m₂ :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hl₀ _)
  have hD0 : 0 ≤ D * logScale N ^ m₂ :=
    mul_nonneg (zero_le_one.trans (le_max_left _ _)) (pow_nonneg hl₀ _)
  have htests : ∀ b, ArrTests F L χ b (Z (L.I.from' b)) (yv F L Z U b) κ (Ct * logScale N ^ mt)
      (C₁ * logScale N ^ m₂) c₁ S₀ S := h.tests
  have hmain : pth_total S (Kept F L Z K c' S Q) (fun i j => pth_W F L Z U κ b z i j *
      (L.ℓ ^ 2 / scTau N * ∑ k ∈ (S.erase i).erase j,
        (Tw F L b (Z (L.I.from' b)) (Icc L.I.b L.T') i k * (err F L Z U i + err F L Z U k) +
          Tw F L b (Z (L.I.from' b)) (Icc L.I.b L.T') j k * (err F L Z U j + err F L Z U k)))) ≤
      H * logScale N ^ mH * (10 * tiny L c₁ + 2 * (D * logScale N ^ m₂ + 1) * tiny L e) := by
    rcases le_or_gt 0 (C₁ * logScale N ^ m₂) with hpos | hneg
    · refine (ers_small_sum hn ht' hh hOuter h hM hpos hdev herr _ hR hdir b z hz htw
        (hterms b z hz).1 (hterms b z hz).2).trans (mul_le_mul_of_nonneg_left ?_ hM)
      have hte : 0 ≤ tiny L e := by
        unfold tiny likelihoodScale
        exact mul_nonneg (Real.rpow_nonneg hn₀.le _) (mul_nonneg (Real.rpow_nonneg hn₀.le _) hh.le)
      have hae : tiny L a ≤ tiny L e := pth_tiny_mono hn hh.le (by linarith)
      have hD1 : 0 ≤ 2 * (C₁ * logScale N ^ m₂ + 1) := by linarith
      refine add_le_add le_rfl ((mul_le_mul_of_nonneg_left hae hD1).trans
        (mul_le_mul_of_nonneg_right ?_ hte))
      linarith
    · have hSe : S = ∅ := by
        refine Finset.eq_empty_of_forall_notMem fun i hi => ?_
        have := (htests b).tubes.row i hi
        have h0 : 0 ≤ ∑ k ∈ Finset.univ.erase i, Tw F L b (Z (L.I.from' b)) (Icc F.α F.θ) i k :=
          Finset.sum_nonneg fun k _ => pth_prop_T_nonneg F L Z b i k
        linarith
      have ht0 (x : ℝ) : 0 ≤ tiny L x := by
        unfold tiny likelihoodScale
        exact mul_nonneg (Real.rpow_nonneg hn₀.le _) (mul_nonneg (Real.rpow_nonneg hn₀.le _) hh.le)
      have h0 : pth_total S (Kept F L Z K c' S Q) (fun i j => pth_W F L Z U κ b z i j *
          (L.ℓ ^ 2 / scTau N * ∑ k ∈ (S.erase i).erase j,
            (Tw F L b (Z (L.I.from' b)) (Icc L.I.b L.T') i k * (err F L Z U i + err F L Z U k) +
              Tw F L b (Z (L.I.from' b)) (Icc L.I.b L.T') j k * (err F L Z U j + err F L Z U k)))) = 0 := by
        rw [pth_total]
        exact Finset.sum_eq_zero fun i hi => absurd hi (by rw [hSe]; simp)
      rw [h0]
      exact mul_nonneg hM (add_nonneg (mul_nonneg (by norm_num) (ht0 _))
        (mul_nonneg (mul_nonneg (by norm_num) (add_nonneg hD0 zero_le_one)) (ht0 _)))
  refine hmain.trans ?_
  have hce : tiny L c₁ ≤ tiny L e := pth_tiny_mono hn hh.le (by
    have := min_le_left c₁ a
    simp only [e]
    linarith)
  have hte : 0 ≤ tiny L e := by
    unfold tiny likelihoodScale
    exact mul_nonneg (Real.rpow_nonneg hn₀.le _) (mul_nonneg (Real.rpow_nonneg hn₀.le _) hh.le)
  have hpow : 1 ≤ logScale N ^ m₂ := one_le_pow₀ hl
  have hfin : H * logScale N ^ mH * (10 * tiny L c₁ + 2 * (D * logScale N ^ m₂ + 1) * tiny L e) ≤
      H * (10 + 2 * (D + 1)) * logScale N ^ (mH + m₂) * tiny L e := by
    have hD1 : (1:ℝ) ≤ D := le_max_left _ _
    have h1 : 10 * tiny L c₁ + 2 * (D * logScale N ^ m₂ + 1) * tiny L e ≤
        (10 + 2 * (D + 1)) * logScale N ^ m₂ * tiny L e := by
      have h3 : 10 + 2 * (D * logScale N ^ m₂ + 1) ≤ (10 + 2 * (D + 1)) * logScale N ^ m₂ := by
        linear_combination 12 * hpow
      refine le_trans ?_ (mul_le_mul_of_nonneg_right h3 hte)
      rw [add_mul (10:ℝ)]
      exact add_le_add (mul_le_mul_of_nonneg_left hce (by norm_num)) le_rfl
    refine (mul_le_mul_of_nonneg_left h1 hM).trans_eq ?_
    rw [pow_add]
    ring
  exact hfin.trans (habs N (by omega) hn L hh.le (e / 2) le_rfl)

end ChaosF.Proofs
