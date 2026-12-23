module

public import RepulsiveChaos.Infra.Flow.Regular
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! The collision tube in a finite time window, with an eta-uniform volume estimate. -/
@[expose] public section
namespace RepulsiveChaos

open CoulombCutoff MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal

def collisionTube {N : ℕ} (ε σ η R m : ℝ) : Set (Config N) :=
  {Z | ‖Z‖ ≤ R ∧ ∃ t ∈ Icc (-m) m, ∃ i j : Fin N, i ≠ j ∧
    ‖(regularFlow ε σ η t Z i).1 - (regularFlow ε σ η t Z j).1‖ ≤ η}

private def pairTube {N : ℕ} (B r : ℝ) (i j : Fin N) : Set (Config N) :=
  {Z | ‖Z‖ ≤ B ∧ ‖(Z i).1-(Z j).1‖ ≤ r}

private theorem pairTube_closed {N : ℕ} (B r : ℝ) (i j : Fin N) :
    IsClosed (pairTube B r i j) := by
  change IsClosed ({Z : Config N | ‖Z‖ ≤ B} ∩ {Z | ‖(Z i).1-(Z j).1‖ ≤ r})
  apply IsClosed.inter
  · exact isClosed_le continuous_norm continuous_const
  · exact isClosed_le (by fun_prop) continuous_const

set_option maxHeartbeats 1000000 in
/-- Conditioning on one particle in a bounded configuration box costs a three-dimensional ball. -/
private theorem pairTube_bound {n : ℕ} (B : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (r : ℝ), 0 ≤ r → ∀ i j : Fin (n+1), i ≠ j →
      volume (pairTube B r i j) ≤ ENNReal.ofReal (C*r^3) := by
  letI : ∀ _ : Fin n, SigmaFinite (volume : Measure Phase) := fun _ => inferInstance
  letI : ∀ _ : Fin n, IsFiniteMeasureOnCompacts (volume : Measure Phase) := fun _ => inferInstance
  letI : IsFiniteMeasureOnCompacts (volume : Measure (Config n)) := by rw [volume_pi]; exact Measure.pi.isFiniteMeasureOnCompacts _
  letI : SigmaFinite (volume : Measure (Config n)) := by rw [volume_pi]; infer_instance
  let D : ENNReal := volume (closedBall (0 : Config n) B) *
    volume (closedBall (0 : Pos) B) * ENNReal.ofReal (Real.pi * 4 / 3)
  have hD : D ≠ ⊤ := by
    dsimp [D]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ((measure_closedBall_lt_top (μ := (volume : Measure (Config n))) (x:=0) (r:=B)).ne) ((measure_closedBall_lt_top (μ := (volume : Measure Pos)) (x:=0) (r:=B)).ne)) ENNReal.ofReal_ne_top
  refine ⟨D.toReal, ENNReal.toReal_nonneg, ?_⟩
  intro r hr i j hij
  obtain ⟨k,hk⟩ := Fin.exists_succAbove_eq hij.symm
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => Phase) i
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => (volume : Measure Phase)) i
  let S := e.symm ⁻¹' pairTube B r i j
  have hS : MeasurableSet S := e.symm.measurable (pairTube_closed B r i j).measurableSet
  have heq : volume (pairTube B r i j) = ((volume : Measure Phase).prod (volume : Measure (Config n))) S := by
    simpa only [← volume_pi] using (hmp.symm.measure_preimage (pairTube_closed B r i j).measurableSet.nullMeasurableSet).symm
  rw [heq, Measure.prod_apply_symm hS]
  have hfiber (Y : Config n) :
      (volume : Measure Phase) ((fun z : Phase => (z,Y)) ⁻¹' S) ≤
        (closedBall (0 : Config n) B).indicator
          (fun _ => (volume : Measure Pos) (closedBall (Y k).1 r) * volume (closedBall (0 : Pos) B)) Y := by
    classical
    by_cases hY : Y ∈ closedBall (0 : Config n) B
    · rw [indicator_of_mem hY]
      have hsub : (fun z : Phase => (z,Y)) ⁻¹' S ⊆
          closedBall (Y k).1 r ×ˢ closedBall (0 : Pos) B := by
        intro z hz
        simp only [mem_preimage, S, e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply] at hz
        have hz1 : ‖(@Fin.insertNth n (fun _ => Phase) i z Y : Config (n+1))‖ ≤ B := hz.1
        have hz2 := hz.2
        rw [← hk, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same] at hz2
        refine ⟨by simpa [dist_eq_norm] using hz2, ?_⟩
        have hh := (norm_le_pi_norm (@Fin.insertNth n (fun _ => Phase) i z Y) i).trans hz1
        rw [Fin.insertNth_apply_same] at hh
        exact mem_closedBall_zero_iff.mpr ((norm_snd_le z).trans hh)
      exact (measure_mono hsub).trans (by change ((volume : Measure Pos).prod (volume : Measure Pos)) _ ≤ _; rw [Measure.prod_prod])
    · rw [indicator_of_notMem hY]
      have hempty : (fun z : Phase => (z,Y)) ⁻¹' S = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro z hz
        simp only [mem_preimage, S, e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply] at hz
        apply hY
        apply mem_closedBall_zero_iff.mpr
        refine (pi_norm_le_iff_of_nonneg ?_).mpr fun l => ?_
        · exact (norm_nonneg _).trans hz.1
        · have hh := (norm_le_pi_norm (@Fin.insertNth n (fun _ => Phase) i z Y) (i.succAbove l)).trans hz.1
          simpa only [Fin.insertNth_apply_succAbove] using hh
      simp [hempty]
  calc
    _ ≤ ∫⁻ Y : Config n, (closedBall (0 : Config n) B).indicator
        (fun _ => ENNReal.ofReal r ^ 3 * ENNReal.ofReal (Real.pi * 4 / 3) *
          volume (closedBall (0 : Pos) B)) Y := by
          apply lintegral_mono
          intro Y
          simpa only [EuclideanSpace.volume_closedBall_fin_three] using hfiber Y
    _ = ENNReal.ofReal (D.toReal*r^3) := by
      rw [lintegral_indicator (isClosed_closedBall.measurableSet), lintegral_const, Measure.restrict_apply_univ]
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hD,
          ENNReal.ofReal_pow hr]
      simp only [D]
      ac_rfl

private theorem tube_closed {N : ℕ} {ε σ η R m : ℝ}
    (hc : Continuous (fun p : ℝ × Config N => regularFlow ε σ η p.1 p.2)) :
    IsClosed (collisionTube (N:=N) ε σ η R m) := by
  classical
  let S (i j : Fin N) : Set (ℝ × Config N) :=
    (Icc (-m) m ×ˢ closedBall 0 R) ∩
      {p | i ≠ j ∧ ‖(regularFlow ε σ η p.1 p.2 i).1 -
        (regularFlow ε σ η p.1 p.2 j).1‖ ≤ η}
  have hS (i j : Fin N) : IsCompact (S i j) := by
    apply (isCompact_Icc.prod (isCompact_closedBall _ _)).inter_right
    exact (isClosed_const).inter (isClosed_le (by
      exact (((continuous_fst.comp (continuous_apply i)).comp hc).sub
        ((continuous_fst.comp (continuous_apply j)).comp hc)).norm) continuous_const)
  have he : collisionTube (N:=N) ε σ η R m = ⋃ i : Fin N, ⋃ j : Fin N, Prod.snd '' S i j := by
    ext Z
    simp only [collisionTube, mem_setOf_eq, mem_iUnion, mem_image, S, mem_inter_iff, mem_prod,
      mem_closedBall_zero_iff, Prod.exists]
    constructor
    · rintro ⟨hZ,t,ht,i,j,hij,h⟩
      exact ⟨i,j,t,Z,⟨⟨ht,hZ⟩,⟨hij,h⟩⟩,rfl⟩
    · rintro ⟨i,j,t,Y,⟨⟨ht,hY⟩,⟨hij,h⟩⟩,rfl⟩
      exact ⟨hY,t,ht,i,j,hij,h⟩
  rw [he]
  exact isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite fun j =>
    ((hS i j).image continuous_snd).isClosed

/-- Deterministic mesh collision-tube estimate. -/
theorem collisionTube_bound {N : ℕ} {ε σ R m : ℝ}
    (hε : 0 < ε) (hσ : 0 < σ) (hσ' : σ < 1) (hR : 0 ≤ R) (hm : 0 ≤ m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ η : ℝ, 0 < η → η ≤ min ε 1 →
      MeasurableSet (collisionTube (N := N) ε σ η R m) ∧
      volume (collisionTube (N := N) ε σ η R m) ≤ ENNReal.ofReal (C * η^2) := by
  classical
  cases N with
  | zero =>
    refine ⟨0,le_rfl, fun η hη hηε => ?_⟩
    have he : collisionTube (N:=0) ε σ η R m = ∅ := by
      ext Z; simp [collisionTube]
    simp [he]
  | succ n =>
    let E : ℝ := ε^(-2:ℝ)
    have hE : 0 ≤ E := Real.rpow_nonneg hε.le _
    let V := R+m*E
    have hV : 0 ≤ V := add_nonneg hR (mul_nonneg hm hE)
    let B := R+m*R+m^2*E+V
    have hB : 0 ≤ B := by dsimp [B]; positivity
    obtain ⟨C,hC,hpair⟩ := pairTube_bound (n:=n) B
    let A : ℝ := (n+1:ℝ)^2 * (4*m*(V+1)+1) * (8*C)
    have hA : 0 ≤ A := by dsimp [A]; positivity
    refine ⟨A,hA,fun η hη hηmin => ?_⟩
    have hηε := hηmin.trans (min_le_left _ _)
    have hη1 := hηmin.trans (min_le_right _ _)
    obtain ⟨hc,_,_,hmp,hbounds⟩ := regularFlow_facts (N:=n+1) hε hσ hσ' hη hηε
    refine ⟨(tube_closed hc).measurableSet,?_⟩
    let δ : ℝ := η/(2*(V+1))
    have hδ : 0 < δ := by dsimp [δ]; positivity
    let K := ⌊2*m/δ⌋₊+1
    let u (k : Fin K) := -m+(k:ℝ)*δ
    have hu (k : Fin K) : u k ∈ Icc (-m) m := by
      have hk : (k:ℕ) ≤ ⌊2*m/δ⌋₊ := by have := k.isLt; dsimp [K] at this; omega
      have hk' : (k:ℝ) ≤ 2*m/δ := (Nat.cast_le.mpr hk).trans (Nat.floor_le (by positivity))
      have hh := (le_div_iff₀ hδ).mp hk'
      exact ⟨by dsimp [u]; linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) (k:ℕ)) hδ.le],by dsimp [u]; linarith⟩
    have hcover (t : ℝ) (ht : t ∈ Icc (-m) m) : ∃ k : Fin K, |t-u k| ≤ δ := by
      let a := (t+m)/δ
      have ha : 0 ≤ a := div_nonneg (by linarith [ht.1]) hδ.le
      have hal : a ≤ 2*m/δ := div_le_div_of_nonneg_right (by linarith [ht.2]) hδ.le
      have hk : ⌊a⌋₊ < K := Nat.lt_succ_of_le (Nat.floor_mono hal)
      refine ⟨⟨⌊a⌋₊,hk⟩,?_⟩
      have h1 := Nat.floor_le ha
      have h2 := Nat.lt_floor_add_one a
      have h3 : a*δ=t+m := by dsimp [a]; field_simp
      rw [abs_le]
      change -δ ≤ t-(-m+(⌊a⌋₊:ℝ)*δ) ∧ t-(-m+(⌊a⌋₊:ℝ)*δ) ≤ δ
      constructor <;> nlinarith [mul_le_mul_of_nonneg_right h1 hδ.le,
        mul_lt_mul_of_pos_right h2 hδ]
    have hvel (z : Config (n+1)) (hz : ‖z‖ ≤ R) (t : ℝ) (ht : t ∈ Icc (-m) m) (i : Fin (n+1)) :
        ‖(regularFlow ε σ η t z i).2‖ ≤ V := by
      have ha : |t| ≤ m := abs_le.mpr ht
      have hzv := (norm_snd_le (z i)).trans ((norm_le_pi_norm z i).trans hz)
      exact (hbounds z t i).1.trans (add_le_add hzv (mul_le_mul_of_nonneg_right ha hE))
    have hbox (z : Config (n+1)) (hz : ‖z‖ ≤ R) (t : ℝ) (ht : t ∈ Icc (-m) m) :
        ‖regularFlow ε σ η t z‖ ≤ B := by
      have ha : |t| ≤ m := abs_le.mpr ht
      apply (pi_norm_le_iff_of_nonneg hB).mpr
      intro i
      have hx := (norm_fst_le (z i)).trans ((norm_le_pi_norm z i).trans hz)
      have hv := (norm_snd_le (z i)).trans ((norm_le_pi_norm z i).trans hz)
      have hd := (hbounds z t i).2
      have hD : ‖(regularFlow ε σ η t z i).1-(z i).1‖ ≤ m*R+m^2*E := hd.trans (add_le_add
        (mul_le_mul ha hv (norm_nonneg _) hm)
        (mul_le_mul_of_nonneg_right (by rw [← sq_abs t]; gcongr) hE))
      change max ‖(regularFlow ε σ η t z i).1‖ ‖(regularFlow ε σ η t z i).2‖ ≤ B
      apply max_le
      · calc _ ≤ ‖(regularFlow ε σ η t z i).1-(z i).1‖+‖(z i).1‖ := by
                 simpa using norm_add_le ((regularFlow ε σ η t z i).1-(z i).1) (z i).1
             _ ≤ B := by dsimp [B]; linarith
      · exact (hvel z hz t ht i).trans (by dsimp [B]; linarith [mul_nonneg hm hR, mul_nonneg (sq_nonneg m) hE])
    have hmove (z : Config (n+1)) (hz : ‖z‖ ≤ R) (s t : ℝ)
        (hs : s ∈ Icc (-m) m) (ht : t ∈ Icc (-m) m) (i : Fin (n+1)) :
        ‖(regularFlow ε σ η t z i).1-(regularFlow ε σ η s z i).1‖ ≤ V*|t-s| := by
      let X := fun t => (regularFlow ε σ η t z i).1
      let W := fun t => (regularFlow ε σ η t z i).2
      have hX (t : ℝ) : HasDerivAt X (W t) t := by
        have h := ((ContinuousLinearMap.fst ℝ Pos Pos).comp
          (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin (n+1) => Phase) i)).hasFDerivAt.comp_hasDerivAt t
          ((regularFlow_trajectory hε hσ hσ' hη hηε z).2 t)
        exact h
      have hsub : uIcc s t ⊆ Icc (-m) m := uIcc_subset_Icc hs ht
      have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun q hq => (hX q).hasDerivWithinAt) (fun q hq => hvel z hz q (hsub hq) i)
        (convex_uIcc (𝕜:=ℝ) s t) left_mem_uIcc right_mem_uIcc
      simpa [Real.norm_eq_abs] using hh
    let T (k : Fin K) (i j : Fin (n+1)) : Set (Config (n+1)) :=
      if i ≠ j then (regularFlow ε σ η (u k)) ⁻¹' pairTube B (2*η) i j else ∅
    have hsub : collisionTube (N:=n+1) ε σ η R m ⊆ ⋃ k, ⋃ i, ⋃ j, T k i j := by
      rintro z ⟨hz,t,ht,i,j,hij,hsmall⟩
      obtain ⟨k,hk⟩ := hcover t ht
      refine mem_iUnion.mpr ⟨k,mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨j,?_⟩⟩⟩
      simp only [T, if_pos hij, mem_preimage, pairTube, mem_setOf_eq]
      refine ⟨hbox z hz _ (hu k),?_⟩
      have hi := hmove z hz (u k) t (hu k) ht i
      have hj := hmove z hz (u k) t (hu k) ht j
      let a := (regularFlow ε σ η (u k) z i).1
      let b := (regularFlow ε σ η (u k) z j).1
      let a' := (regularFlow ε σ η t z i).1
      let b' := (regularFlow ε σ η t z j).1
      change ‖a-b‖ ≤ _
      have hsum : ‖a-b‖ ≤ ‖a'-b'‖+‖a'-a‖+‖b'-b‖ := by
        calc ‖a-b‖ = ‖(a'-b')-(a'-a)+(b'-b)‖ := by congr 1; abel
             _ ≤ ‖(a'-b')-(a'-a)‖+‖b'-b‖ := norm_add_le _ _
             _ ≤ _ := add_le_add (norm_sub_le _ _) le_rfl
      have hlim : 2*V*δ ≤ η := by
        dsimp [δ]
        field_simp
        nlinarith
      exact hsum.trans (by dsimp [a,b,a',b'] at *; nlinarith [mul_le_mul_of_nonneg_left hk hV])
    have hT (k : Fin K) (i j : Fin (n+1)) : volume (T k i j) ≤ ENNReal.ofReal (8*C*η^3) := by
      by_cases hij : i ≠ j
      · simp only [T,if_pos hij]
        rw [(hmp (u k)).measure_preimage (pairTube_closed B (2*η) i j).measurableSet.nullMeasurableSet]
        convert hpair (2*η) (by positivity) i j hij using 2 <;> ring
      · simp only [T,if_neg hij,measure_empty]; exact zero_le
    have hcount : (K:ℝ)*η ≤ 4*m*(V+1)+1 := by
      have hk : (K:ℝ) ≤ 2*m/δ+1 := by
        dsimp [K]; push_cast; linarith [Nat.floor_le (show 0 ≤ 2*m/δ by positivity)]
      have heq : (2*m/δ)*η=4*m*(V+1) := by dsimp [δ]; field_simp; ring
      nlinarith [mul_le_mul_of_nonneg_right hk hη.le]
    calc
      volume (collisionTube ε σ η R m) ≤ volume (⋃ k, ⋃ i, ⋃ j, T k i j) := measure_mono hsub
      _ ≤ ∑ k : Fin K, ∑ i : Fin (n+1), ∑ j : Fin (n+1), volume (T k i j) := by
        refine (measure_iUnion_le _).trans ?_
        rw [tsum_fintype]
        apply Finset.sum_le_sum
        intro k hk
        refine (measure_iUnion_le _).trans ?_
        rw [tsum_fintype]
        apply Finset.sum_le_sum
        intro i hi
        simpa only [tsum_fintype] using measure_iUnion_le (fun j => T k i j)
      _ ≤ ∑ k : Fin K, ∑ i : Fin (n+1), ∑ j : Fin (n+1), ENNReal.ofReal (8*C*η^3) := by
        gcongr
        exact hT _ _ _
      _ = ENNReal.ofReal ((K:ℝ)*(n+1:ℝ)^2*(8*C*η^3)) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [ENNReal.ofReal_mul (show 0 ≤ (K:ℝ)*(n+1:ℝ)^2 by positivity),
          ENNReal.ofReal_mul (Nat.cast_nonneg (α:=ℝ) K),
          ENNReal.ofReal_pow (show 0 ≤ (n+1:ℝ) by positivity)]
        simp only [ENNReal.ofReal_natCast, ← Nat.cast_succ]
        ring

      _ ≤ ENNReal.ofReal (A*η^2) := by
        apply ENNReal.ofReal_le_ofReal
        dsimp [A]
        have hh := mul_le_mul_of_nonneg_right hcount (show 0 ≤ (n+1:ℝ)^2*(8*C)*η^2 by positivity)
        nlinarith only [hh]

end RepulsiveChaos
