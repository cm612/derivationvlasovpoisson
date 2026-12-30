module

public import ChaosF.Gen.DensBasicE
public import ChaosF.Section7.Proofs.ArrExtPair
public import ChaosF.Section7.Proofs.ArrExtBias
public import ChaosF.Section7.Proofs.TwoVisitSide
public import ChaosF.Section4.Proofs.PointwiseContinuity

/-! # Splitting a reference exterior impulse on one array -/

@[expose] public section
namespace ChaosF.Proofs

open Set MeasureTheory S6 S7

theorem arr_ext_split_identity {N : ℕ} (g : Fin N → Pos) (m v : Pos)
    (J K : Finset (Fin N)) {i j k : Fin N} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hd : Disjoint J K) (hJK : J ∪ K = ((Finset.univ.erase i).erase j).erase k) :
    (∑ l ∈ Finset.univ.erase i, g l) - v =
      (∑ l ∈ J, (g l-m)) + (∑ l ∈ K, (g l-m)) +
        (((N:ℝ)-3) • m-v) + g j + g k := by
  classical
  have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm,Finset.mem_univ _⟩
  have hk₁ : k ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hik.symm,Finset.mem_univ _⟩
  have hk : k ∈ (Finset.univ.erase i).erase j := Finset.mem_erase.mpr ⟨hjk.symm,hk₁⟩
  have hc : (J.card:ℝ) + K.card = (N:ℝ)-3 := by
    have hn : 3 ≤ N := by
      have hh := Finset.card_pos.mpr ⟨k,hk⟩
      rw [Finset.card_erase_of_mem hj, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ, Fintype.card_fin] at hh
      omega
    have he := congrArg Finset.card hJK
    rw [Finset.card_union_of_disjoint hd, Finset.card_erase_of_mem hk,
      Finset.card_erase_of_mem hj, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin] at he
    have he' : J.card+K.card+3 = N := by omega
    have hr : (J.card:ℝ) + K.card+3 = N := by exact_mod_cast he'
    linarith only [hr]
  have hsum := Finset.sum_union (f := g) hd
  rw [hJK] at hsum
  have hjg := Finset.sum_erase_add (s := Finset.univ.erase i) g hj
  have hkg := Finset.sum_erase_add (s := (Finset.univ.erase i).erase j) g hk
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  simp only [Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ]
  rw [← hc, add_smul]
  rw [← hjg, ← hkg, hsum]
  abel

private theorem arr_ext_split_subinterval {a b s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (f : ℝ → Pos) (hf : IntervalIntegrable f volume a b) :
    ‖∫ u in s..t, f u‖ ≤ ∫ u in a..b, ‖f u‖ := by
  wlog hst : s ≤ t generalizing s t with H
  · rw [intervalIntegral.integral_symm t s, norm_neg]
    exact H ht hs (le_of_not_ge hst)
  exact (intervalIntegral.norm_integral_le_integral_norm hst).trans
    (intervalIntegral.integral_mono_interval hs.1 hst ht.2
      (Filter.Eventually.of_forall fun _ => norm_nonneg _) hf.norm)

theorem arr_ext_split_partial {a b s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (f g p v w q : ℝ → Pos)
    (hf : IntervalIntegrable f volume a b) (hg : IntervalIntegrable g volume a b)
    (hp : IntervalIntegrable p volume a b) (hv : IntervalIntegrable v volume a b)
    (hw : IntervalIntegrable w volume a b)
    (hq : ∀ u ∈ Icc a b, q u = f u + g u + p u + v u + w u)
    (F G : ℝ) (hF : ∀ u ∈ Icc a b, ‖∫ r in a..u, f r‖ ≤ F)
    (hG : ∀ u ∈ Icc a b, ‖∫ r in a..u, g r‖ ≤ G) :
    ‖∫ u in s..t, q u‖ ≤ 2*F + 2*G + (∫ u in a..b, ‖p u‖) +
      (∫ u in a..b, ‖v u‖) + ∫ u in a..b, ‖w u‖ := by
  have hi {r : ℝ → Pos} (hr : IntervalIntegrable r volume a b) :
      IntervalIntegrable r volume s t :=
    hr.mono_set (by rw [uIcc_of_le (hs.1.trans hs.2)]; exact uIcc_subset_Icc hs ht)
  have he : (∫ u in s..t, q u) =
      (∫ u in s..t, f u) + (∫ u in s..t, g u) + (∫ u in s..t, p u) +
        (∫ u in s..t, v u) + (∫ u in s..t, w u) := by
    have hu : (∫ u in s..t, q u) = ∫ u in s..t, f u + g u + p u + v u + w u :=
      intervalIntegral.integral_congr (fun u hu => hq u (uIcc_subset_Icc hs ht hu))
    rw [hu, intervalIntegral.integral_add (hi (((hf.add hg).add hp).add hv)) (hi hw),
      intervalIntegral.integral_add (hi ((hf.add hg).add hp)) (hi hv),
      intervalIntegral.integral_add (hi (hf.add hg)) (hi hp),
      intervalIntegral.integral_add (hi hf) (hi hg)]
  have hcenter (r : ℝ → Pos) (hr : IntervalIntegrable r volume a b)
      (R : ℝ) (hR : ∀ u ∈ Icc a b, ‖∫ v in a..u, r v‖ ≤ R) :
      ‖∫ v in s..t, r v‖ ≤ 2*R := by
    have hs' := hr.mono_set (by
      rw [uIcc_of_le hs.1, uIcc_of_le (hs.1.trans hs.2)]
      exact Icc_subset_Icc le_rfl hs.2)
    have ht' := hr.mono_set (by
      rw [uIcc_of_le ht.1, uIcc_of_le (ht.1.trans ht.2)]
      exact Icc_subset_Icc le_rfl ht.2)
    rw [← intervalIntegral.integral_interval_sub_left ht' hs']
    exact (norm_sub_le _ _).trans ((add_le_add (hR t ht) (hR s hs)).trans_eq (by ring))
  rw [he]
  refine (norm_add_le _ _).trans (add_le_add ?_ (arr_ext_split_subinterval hs ht w hw))
  refine (norm_add_le _ _).trans (add_le_add ?_ (arr_ext_split_subinterval hs ht v hv))
  refine (norm_add_le _ _).trans (add_le_add ?_ (arr_ext_split_subinterval hs ht p hp))
  exact (norm_add_le _ _).trans (add_le_add (hcenter f hf F hF) (hcenter g hg G hG))

theorem arr_ext_split (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf : ℝ) : ∃ C : ℝ, 0<C ∧ ∃ n : ℕ,
      ∀ (F : Pred) (N : ℕ) (L : Restart N) (b : Bool), n ≤ N →
      F.Setup (L.I.from' b) P Bs T pad Cf cf N → (∃ A, L.Ok F A) →
      F.E.ε N ≤ dPlus L.I.h N /16 →
      ∀ (J K : Finset (Fin N)) (Z : Config N) (i j k : Fin N), i≠j → i≠k → j≠k →
      Disjoint J K → J ∪ K = ((Finset.univ.erase i).erase j).erase k →
      extA F L χ b Z i ≤ C*(arr_ext_A F.E L.I b χ J Z (Z i) + arr_ext_A F.E L.I b χ K Z (Z i) +
        L.sq*(1+(scTau N^3+‖(Z i).2-(Z j).2‖)⁻¹+(scTau N^3+‖(Z i).2-(Z k).2‖)⁻¹)) := by
  obtain ⟨C,hC,n,hpair⟩ := arr_ext_pair P Bs T pad Cf cf χ hχ
  obtain ⟨D,hD,hbias⟩ := arr_ext_bias χ hχ pad Cf cf
  refine ⟨2+C+D,by positivity,max 3 n,?_⟩
  intro F N L b hn h ho hεd J K Z i j k hij hik hjk hd hJK
  obtain ⟨A,hok⟩ := ho
  let I := L.I
  let s := I.from' b
  let d := dPlus I.h N
  let μ := RepulsiveChaos.markLaw F.E.f s
  have hN : 3 ≤ N := by omega
  have ht : I.InTime F.E.T := ⟨h.ok.start.trans hok.start,hok.order,
    hok.suffix.trans (hok.stop.trans h.ok.stop),hok.len⟩
  have hs := miss_from_mem ht b
  have hpad := miss_padded h.env ht
  haveI : IsProbabilityMeasure μ := (dns_markLaw_facts h.env.data.toDensData s (hpad hs)).1
  obtain ⟨_,_,_,hqd,_,_,hscale,_⟩ := arr_ext_scales L h.two ⟨A,hok⟩
  have hNp : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hd₀ : 0 < d := (inv_pos.mpr hNp).trans_le hqd
  have hε : 0 < F.E.ε N := Real.rpow_pos_of_pos hNp _
  let c (u : ℝ) := max I.a (min u I.b)
  have hcm (u : ℝ) : c u ∈ Icc I.a I.b :=
    ⟨le_max_left _ _,max_le ht.order (min_le_right _ _)⟩
  have hce (u : ℝ) (hu : u ∈ Icc I.a I.b) : c u = u := by
    simp [c,min_eq_left hu.2,max_eq_right hu.1]
  let g (u : ℝ) (z : Phase) := arr_ext_g F.E I b χ (Z i) (c u) z
  let g₀ := arr_ext_g F.E I b χ (Z i)
  have hge (u : ℝ) (hu : u ∈ Icc I.a I.b) : g u = g₀ u := by dsimp only [g,g₀]; rw [hce u hu]
  have hg : Continuous (Function.uncurry g) := by
    have hf := visit_flow_continuous_on_clock h.env.flow (hpad hs) c
      (continuous_const.max (continuous_id.min continuous_const)) (fun u => hpad (hcm u))
    have hleft := (hf.comp (continuous_const.prodMk continuous_fst :
      Continuous (fun p : ℝ × Phase => (Z i,p.1)))).fst
    have hright := (hf.comp continuous_swap).fst
    exact ((miss_out_cont χ F.E.ζ hχ h.env.cut _ _ hε hd₀).comp (hleft.sub hright)).const_smul (charge N)
  have hgb (u : ℝ) (_hu : u ∈ Icc I.a I.b) (z : Phase) :
      ‖g u z‖ ≤ charge N*(16/d^2) := by
    change ‖charge N • outForce χ F.E.ζ (F.E.ε N) d _‖ ≤ _
    have hqn : 0 ≤ charge N := inv_nonneg.mpr hNp.le
    rw [norm_smul, Real.norm_of_nonneg hqn]
    exact mul_le_mul_of_nonneg_left (xt_out_le hχ h.env.cut hε hd₀ _).2 (inv_nonneg.mpr hNp.le)
  let m (u : ℝ) := ∫ z, g u z ∂μ
  let Q (u : ℝ) := ChaosF.E F.E.f u (F.E.φ u s (Z i)).1
  let bias (u : ℝ) := ((N:ℝ)-3) • m u - Q u
  let fJ (u : ℝ) := ∑ l ∈ J, (g u (Z l) - m u)
  let fK (u : ℝ) := ∑ l ∈ K, (g u (Z l) - m u)
  have hgi (z : Phase) := arr_weighted_ui_integrable g hg.measurable ht.order hgb z
  have hgc (z : Phase) := arr_weighted_ui_center_integrable g μ hg.measurable ht.order hgb z
  have hmi : IntervalIntegrable m volume I.a I.b := by
    have h := (hgi (Z i)).sub (hgc (Z i))
    convert h using 1
    ext u
    exact (sub_sub_cancel _ _).symm
  have hQi : IntervalIntegrable Q volume I.a I.b :=
    (pointwise_field_cont h.env I ht b (fun _ => Z) i).intervalIntegrable_of_Icc ht.order
  have hms : IntervalIntegrable (fun u => ((N:ℝ)-3) • m u) volume I.a I.b :=
    ⟨hmi.1.fun_smul _,hmi.2.fun_smul _⟩
  have hbi : IntervalIntegrable bias volume I.a I.b := hms.sub hQi
  have hsum (R : Finset (Fin N)) : IntervalIntegrable
      (fun u => ∑ l ∈ R, (g u (Z l) - m u)) volume I.a I.b := by
    rw [show (fun u => ∑ l ∈ R, (g u (Z l) - m u)) =
      ∑ l ∈ R, (fun u => g u (Z l) - m u) from funext (fun u => (Finset.sum_apply u R (fun l u => g u (Z l) - m u)).symm)]
    exact IntervalIntegrable.sum R (fun l _ => hgc (Z l))
  have hA (R : Finset (Fin N)) (u : ℝ) (hu : u ∈ Icc I.a I.b) :
      ‖∫ r in I.a..u, ∑ l ∈ R, (g r (Z l) - m r)‖ ≤ arr_ext_A F.E I b χ R Z (Z i) := by
    have he : (∫ r in I.a..u, ∑ l ∈ R, (g r (Z l) - m r)) = arr_weighted_Z μ R g₀ I.a u Z := by
      unfold arr_weighted_Z
      apply intervalIntegral.integral_congr
      intro r hr
      rw [uIcc_of_le hu.1] at hr
      dsimp only [m]
      rw [hge r ⟨hr.1,hr.2.trans hu.2⟩]
    rw [he]
    apply le_csSup _ (mem_image_of_mem _ hu)
    refine ⟨∫ r in I.a..I.b, ‖∑ l ∈ R, (g r (Z l) - m r)‖,?_⟩
    rintro _ ⟨v,hv,rfl⟩
    have he' : arr_weighted_Z μ R g₀ I.a v Z =
        ∫ r in I.a..v, ∑ l ∈ R, (g r (Z l) - m r) := by
      unfold arr_weighted_Z
      apply intervalIntegral.integral_congr
      intro r hr
      rw [uIcc_of_le hv.1] at hr
      dsimp only [m]
      rw [hge r ⟨hr.1,hr.2.trans hv.2⟩]
    change ‖arr_weighted_Z μ R g₀ I.a v Z‖ ≤ _
    rw [he']
    exact arr_ext_split_subinterval (left_mem_Icc.mpr ht.order) hv _ (hsum R)
  have hbi' : (∫ u in I.a..I.b, ‖bias u‖) ≤ D*L.sq := by
    calc
      _ ≤ ∫ u in I.a..I.b, D*d := by
        apply intervalIntegral.integral_mono_on ht.order hbi.norm intervalIntegrable_const
        intro u hu
        dsimp only [bias,m,Q]
        rw [hge u hu]
        exact hbias hN F.E I h.env ht hεd hqd b (Z i) u hu
      _ = (I.b-I.a)*(D*d) := by rw [intervalIntegral.integral_const,smul_eq_mul]
      _ ≤ I.h*(D*d) := mul_le_mul_of_nonneg_right ht.length (by positivity)
      _ = _ := by rw [show I.h*(D*d) = D*(I.h*d) by ring]; rw [hscale]
  have hpk (r : Fin N) : (∫ u in I.a..I.b, ‖g u (Z r)‖) ≤
      C*L.sq*((scTau N^3+‖(Z i).2-(Z r).2‖)⁻¹) := by
    have he : (∫ u in I.a..I.b, ‖g u (Z r)‖) = ∫ u in I.a..I.b, ‖g₀ u (Z r)‖ := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [uIcc_of_le ht.order] at hu
      change ‖g u (Z r)‖ = ‖g₀ u (Z r)‖
      rw [hge u hu]
    rw [he]
    exact hpair F N L b (by omega) h ⟨A,hok⟩ (Z i) (Z r)
  apply csSup_le ((nonempty_Icc.mpr ht.order).image _)
  rintro _ ⟨t,ht',rfl⟩
  let q (u : ℝ) := (∑ l ∈ Finset.univ.erase i, g₀ u (Z l)) - Q u
  change ‖∫ u in s..t, q u‖ ≤ _
  have hq (u : ℝ) (hu : u ∈ Icc I.a I.b) :
      q u = fJ u + fK u + bias u + g u (Z j) + g u (Z k) := by
    have hsplit := arr_ext_split_identity (fun l => g u (Z l)) (m u) (Q u) J K hij hik hjk hd hJK
    simpa only [q,fJ,fK,bias,hge u hu] using hsplit
  have hbnd := arr_ext_split_partial hs ht' fJ fK bias (fun u => g u (Z j))
    (fun u => g u (Z k)) q (hsum J) (hsum K) hbi (hgi (Z j)) (hgi (Z k)) hq
    _ _ (hA J) (hA K)
  refine hbnd.trans ((add_le_add (add_le_add (add_le_add le_rfl hbi') (hpk j)) (hpk k)).trans ?_)
  have hJA : 0 ≤ arr_ext_A F.E I b χ J Z (Z i) :=
    (norm_nonneg _).trans (hA J I.a (left_mem_Icc.mpr ht.order))
  have hKA : 0 ≤ arr_ext_A F.E I b χ K Z (Z i) :=
    (norm_nonneg _).trans (hA K I.a (left_mem_Icc.mpr ht.order))
  have hsq : 0 ≤ L.sq := Real.sqrt_nonneg _
  have hτ : 0 ≤ scTau N := Real.rpow_nonneg hNp.le _
  have hrate₁ : 0 ≤ (scTau N^3+‖(Z i).2-(Z j).2‖)⁻¹ := by positivity
  have hrate₂ : 0 ≤ (scTau N^3+‖(Z i).2-(Z k).2‖)⁻¹ := by positivity
  calc
    _ ≤ (2+C+D)*arr_ext_A F.E I b χ J Z (Z i) + (2+C+D)*arr_ext_A F.E I b χ K Z (Z i) +
        (2+C+D)*L.sq + (2+C+D)*L.sq*((scTau N^3+‖(Z i).2-(Z j).2‖)⁻¹) +
          (2+C+D)*L.sq*((scTau N^3+‖(Z i).2-(Z k).2‖)⁻¹) := by gcongr <;> linarith
    _ = _ := by ring

end ChaosF.Proofs
