module
public import ChaosF.Barrier.Flow.Energy
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

@[expose] public section
namespace ChaosF.BarrierProofs
open CoulombCutoff MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal

/-! Pair-tube geometry and deterministic time mesh adapt the verified Part D
Tube proof, with the uniform speed and configuration bounds separated from
the particular kernel. -/

def bf_pairTube {N : ℕ} (B r : ℝ) (i j : Fin N) : Set (Config N) :=
  {Z | ‖Z‖ ≤ B ∧ ‖(Z i).1-(Z j).1‖ ≤ r}

theorem bf_pairTube_closed {N : ℕ} (B r : ℝ) (i j : Fin N) :
    IsClosed (bf_pairTube B r i j) := by
  change IsClosed ({Z : Config N | ‖Z‖ ≤ B} ∩ {Z | ‖(Z i).1-(Z j).1‖ ≤ r})
  apply IsClosed.inter
  · exact isClosed_le continuous_norm continuous_const
  · exact isClosed_le (by fun_prop) continuous_const

set_option maxHeartbeats 1000000 in
/-- Conditioning on one particle in a bounded configuration box costs a three-dimensional ball. -/
theorem bf_pairTube_bound {n : ℕ} (B : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (r : ℝ), 0 ≤ r → ∀ i j : Fin (n+1), i ≠ j →
      volume (bf_pairTube B r i j) ≤ ENNReal.ofReal (C*r^3) := by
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
  let S := e.symm ⁻¹' bf_pairTube B r i j
  have hS : MeasurableSet S := e.symm.measurable (bf_pairTube_closed B r i j).measurableSet
  have heq : volume (bf_pairTube B r i j) = ((volume : Measure Phase).prod (volume : Measure (Config n))) S := by
    simpa only [← volume_pi] using (hmp.symm.measure_preimage (bf_pairTube_closed B r i j).measurableSet.nullMeasurableSet).symm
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


def bf_badWindow {N : ℕ} (Φ : ℝ→Config N→Config N) (η m : ℝ) : Set (Config N) :=
  {Z | ∃ t∈Icc (-m) m,∃ i j : Fin N,i≠j∧‖(Φ t Z i).1-(Φ t Z j).1‖≤η}

theorem bf_badWindow_measurable {N : ℕ} (Φ : ℝ→Config N→Config N) (η m : ℝ)
    (hc : Continuous (fun p : ℝ×Config N=>Φ p.1 p.2)) :
    MeasurableSet (bf_badWindow Φ η m) := by
  classical
  let S (R : ℕ) (i j : Fin N) : Set (ℝ×Config N) :=
    (Icc (-m) m ×ˢ closedBall 0 R) ∩
      {p | i≠j∧‖(Φ p.1 p.2 i).1-(Φ p.1 p.2 j).1‖≤η}
  have hS (R : ℕ) (i j : Fin N) : IsCompact (S R i j) := by
    apply (isCompact_Icc.prod (isCompact_closedBall _ _)).inter_right
    exact (isClosed_const).inter (isClosed_le (by
      exact (((continuous_fst.comp (continuous_apply i)).comp hc).sub
        ((continuous_fst.comp (continuous_apply j)).comp hc)).norm) continuous_const)
  have he : bf_badWindow Φ η m= ⋃ R : ℕ,⋃ i : Fin N,⋃ j : Fin N,Prod.snd '' S R i j := by
    ext Z
    simp only [bf_badWindow,mem_setOf_eq,mem_iUnion,mem_image,S,mem_inter_iff,mem_prod,
      mem_closedBall_zero_iff,Prod.exists]
    constructor
    · rintro ⟨t,ht,i,j,hij,h⟩
      obtain ⟨R,hR⟩ := exists_nat_ge ‖Z‖
      exact ⟨R,i,j,t,Z,⟨⟨ht,hR⟩,⟨hij,h⟩⟩,rfl⟩
    · rintro ⟨R,i,j,t,Y,⟨⟨ht,hY⟩,⟨hij,h⟩⟩,rfl⟩
      exact ⟨t,ht,i,j,hij,h⟩
  rw [he]
  exact MeasurableSet.iUnion fun R=>MeasurableSet.iUnion fun i=>MeasurableSet.iUnion fun j=>
    ((hS R i j).image continuous_snd).isClosed.measurableSet

theorem bf_tube_bound {N : ℕ} (m B : ℝ) (hm : 0≤m) (hB : 0≤B) :
    ∃ C : ℝ,0≤C∧∀ η : ℝ,0<η→η≤1→∀ (K : Pos→Pos) (Φ : ℝ→Config N→Config N),
      IsFlow (particleField K) Φ→(∀ t,MeasurePreserving (Φ t) volume volume)→
      ∀ A : Set (Config N),
        (∀ z∈A,∀ t∈Icc (-m) m,∀ i,‖(Φ t z i).1‖≤B∧‖(Φ t z i).2‖≤B)→
      volume (A ∩ bf_badWindow Φ η m)≤ENNReal.ofReal (C*η^2) := by
  classical
  cases N with
  | zero =>
    refine ⟨0,le_rfl,fun η hη hη1 K Φ hΦ hmp A hbounds=>?_⟩
    have he : bf_badWindow (N:=0) Φ η m=∅ := by ext z;simp [bf_badWindow]
    simp [he]
  | succ n =>
    obtain ⟨C,hC,hpair⟩ := bf_pairTube_bound (n:=n) B
    let A₀ : ℝ := (n+1:ℝ)^2*(4*m*(B+1)+1)*(8*C)
    refine ⟨A₀,by dsimp [A₀];positivity,fun η hη hη1 K₀ Φ hΦ hmp A hbounds=>?_⟩
    let V := B
    have hV : 0≤V := hB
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

    have hvel (z : Config (n+1)) (hz : z∈A) (t : ℝ) (ht : t∈Icc (-m) m) (i : Fin (n+1)) :
        ‖(Φ t z i).2‖≤V := (hbounds z hz t ht i).2
    have hbox (z : Config (n+1)) (hz : z∈A) (t : ℝ) (ht : t∈Icc (-m) m) :
        ‖Φ t z‖≤B := by
      apply (pi_norm_le_iff_of_nonneg hB).mpr
      intro i
      exact max_le (hbounds z hz t ht i).1 (hbounds z hz t ht i).2
    have hmove (z : Config (n+1)) (hz : z∈A) (s t : ℝ)
        (hs : s∈Icc (-m) m) (ht : t∈Icc (-m) m) (i : Fin (n+1)) :
        ‖(Φ t z i).1-(Φ s z i).1‖≤V*|t-s| := by
      have hsub : uIcc s t⊆Icc (-m) m := uIcc_subset_Icc hs ht
      have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun q hq=>(bf_path_derivs hΦ z i q).1.hasDerivWithinAt) (fun q hq=>hvel z hz q (hsub hq) i)
        (convex_uIcc (𝕜:=ℝ) s t) left_mem_uIcc right_mem_uIcc
      simpa [Real.norm_eq_abs] using hh
    let T (k : Fin K) (i j : Fin (n+1)) : Set (Config (n+1)) :=
      if i ≠ j then (Φ (u k)) ⁻¹' bf_pairTube B (2*η) i j else ∅
    have hsub : A ∩ bf_badWindow Φ η m ⊆ ⋃ k, ⋃ i, ⋃ j, T k i j := by
      rintro z ⟨hz,t,ht,i,j,hij,hsmall⟩
      obtain ⟨k,hk⟩ := hcover t ht
      refine mem_iUnion.mpr ⟨k,mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨j,?_⟩⟩⟩
      simp only [T, if_pos hij, mem_preimage, bf_pairTube, mem_setOf_eq]
      refine ⟨hbox z hz _ (hu k),?_⟩
      have hi := hmove z hz (u k) t (hu k) ht i
      have hj := hmove z hz (u k) t (hu k) ht j
      let a := (Φ (u k) z i).1
      let b := (Φ (u k) z j).1
      let a' := (Φ t z i).1
      let b' := (Φ t z j).1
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
        rw [(hmp (u k)).measure_preimage (bf_pairTube_closed B (2*η) i j).measurableSet.nullMeasurableSet]
        convert hpair (2*η) (by positivity) i j hij using 2 <;> ring
      · simp only [T,if_neg hij,measure_empty]; exact zero_le
    have hcount : (K:ℝ)*η ≤ 4*m*(V+1)+1 := by
      have hk : (K:ℝ) ≤ 2*m/δ+1 := by
        dsimp [K]; push_cast; linarith [Nat.floor_le (show 0 ≤ 2*m/δ by positivity)]
      have heq : (2*m/δ)*η=4*m*(V+1) := by dsimp [δ]; field_simp; ring
      nlinarith [mul_le_mul_of_nonneg_right hk hη.le]
    calc
      volume (A ∩ bf_badWindow Φ η m) ≤ volume (⋃ k, ⋃ i, ⋃ j, T k i j) := measure_mono hsub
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

      _ ≤ ENNReal.ofReal (A₀*η^2) := by
        apply ENNReal.ofReal_le_ofReal
        dsimp [A₀]
        have hh := mul_le_mul_of_nonneg_right hcount (show 0 ≤ (n+1:ℝ)^2*(8*C)*η^2 by positivity)
        nlinarith only [hh]

end ChaosF.BarrierProofs
