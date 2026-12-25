module

public import ChaosF.Section7.Proofs.ArrExtTest
public import ChaosF.Section7.Proofs.StgBdyZ
public import ChaosF.Section7.Proofs.ArrPositiveSum
public import ChaosF.Section7.Proofs.TclClass

/-! # Trimming conditional weights stable up to a larger majorant under the probe -/

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Classical S6 S7
open scoped ENNReal

def out_o_Envelope {N : ℕ} (F : Pred) (L : Restart N) (b : Bool) (J : Finset (Fin N))
    (g : Config N → (Fin 2 → Phase) → ℝ) (M : ℝ) : Prop :=
  0 ≤ M ∧ Measurable (fun p : Config N × (Fin 2 → Phase) => g p.1 p.2) ∧
    (∀ X Y : Config N, (∀ i ∈ J, X i = Y i) → g X = g Y) ∧
    ∀ X, (N : ℝ≥0∞)^2 * (∫⁻ w in arr_probe_coarse N F (L.I.from' b) L.I.b L.T'
      (arr_rep_speed F L b (n:=0) (8*logScale N^2)), ENNReal.ofReal (g X w)
        ∂Measure.pi fun _ : Fin 2 => RepulsiveChaos.markLaw F.E.f (L.I.from' b)) ≤ ENNReal.ofReal M

theorem out_o_mark {N : ℕ} {F : Pred} {L : Restart N} {b : Bool} {J : Finset (Fin N)}
    {g : Config N → (Fin 2 → Phase) → ℝ} {M : ℝ} (hg : out_o_Envelope F L b J g M)
    (r : ℝ) (hr : 0 < r) :
    ∀ X, (N : ℝ≥0∞)^2 * (Measure.pi fun _ : Fin 2 => RepulsiveChaos.markLaw F.E.f (L.I.from' b))
      (arr_probe_coarse N F (L.I.from' b) L.I.b L.T' (n:=0) (fun w =>
        arr_rep_speed F L b (n:=0) (8*logScale N^2) w ∧ ENNReal.ofReal r ≤ ENNReal.ofReal (g X w)))
      ≤ ENNReal.ofReal (M/r) := by
  intro X
  let μ := Measure.pi fun _ : Fin 2 => RepulsiveChaos.markLaw F.E.f (L.I.from' b)
  let A := arr_probe_coarse N F (L.I.from' b) L.I.b L.T' (arr_rep_speed F L b (n:=0) (8*logScale N^2))
  let H w := ENNReal.ofReal (g X w)
  let B := {w | ENNReal.ofReal r ≤ H w}
  have hH : Measurable H := (hg.2.1.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
  have hB : MeasurableSet B := measurableSet_le measurable_const hH
  suffices (N : ℝ≥0∞)^2 * μ (B ∩ A) ≤ ENNReal.ofReal (M/r) by
    refine le_trans (mul_le_mul_of_nonneg_left (measure_mono ?_) bot_le) this
    exact fun w hw => ⟨hw.1.2,hw.1.1,hw.2⟩
  rw [ENNReal.ofReal_div_of_pos hr,← Measure.restrict_apply hB]
  have hb : μ.restrict A B ≤ (∫⁻ w, H w ∂μ.restrict A) / ENNReal.ofReal r :=
    meas_ge_le_lintegral_div hH.aemeasurable (ENNReal.ofReal_pos.mpr hr).ne'
      ENNReal.ofReal_ne_top
  exact (mul_le_mul_of_nonneg_left hb bot_le).trans (by
    rw [← mul_div_assoc]
    exact ENNReal.div_le_div_right (hg.2.2.2 X) _)

theorem out_o_test (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ a : ℝ)
    (hκ : 0 < κ) (ha : 0 < a) :
    ∃ A : ℝ, 0 < A ∧ ∃ m N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (L : Restart N) (b : Bool),
      N₀ ≤ N → F.Setup (L.I.from' b) P Bs T pad Cf cf N → (∃ C, L.Ok F C) →
      ∀ (J : Finset (Fin N)) (g G : Config N → (Fin 2 → Phase) → ℝ) (M : ℝ),
      out_o_Envelope F L b J G M →
      (∀ X w (ξ : Pos), ‖ξ‖ ≤ 3 →
        g X w ≤ G X (Function.update w 1 ((w 1).1 + scRf N • ξ,(w 1).2))) →
        ∃ G : Set (Config N), SampleGood a 1 (productLaw F.E.f (L.I.from' b) N) G ∧
          ∀ Z ∈ G, ∃ O : Finset (Fin N), (O.card:ℝ) ≤ A*logScale N^m*likelihoodScale N ∧
            arr_ExtTest F L b Z J O κ (A*logScale N^m) (g Z) M := by

  obtain ⟨C,hC,m,N₁,hclass⟩ := stg_class_z 0 a ha 10 256 2
  obtain ⟨D,hD,N₂,hprobe⟩ := arr_ext_probe P hP Bs T pad Cf cf κ hκ 0
  obtain ⟨N₃,hwin⟩ := arr_window_setup P Bs T pad Cf cf
  obtain ⟨N₄,hpad⟩ := arr_probe_window P Bs T pad Cf cf
  obtain ⟨N₅,hscale⟩ := arr_probe_scales Cf 1 one_pos Bs
  obtain ⟨_,_,hμ⟩ := arr_probe_density P Bs T pad Cf cf
  refine ⟨512*(C+C*D),by positivity,m+1,N₁+N₂+N₃+N₄+N₅+3,?_⟩
  intro F N L b hN h ho J g H M hm hshift
  obtain ⟨_,hok⟩ := ho
  obtain ⟨R,hR,hR',hr,hcover⟩ := arr_positive_grid (N:=N) (by omega)
  have hlog := tcl_log_ge_one N (by omega)
  let l := logScale N
  have hl : 1 ≤ l := st_logScale_one h.two
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0<N by omega)
  have hu : Real.log N ≤ l := Real.log_le_log hn (by linarith : (N:ℝ) ≤ 2*N)
  have hM := hm.1
  have hw := hwin N (by omega) F _ h
  have hp : scTau N < pad := by linarith [(hpad F N _ (by omega) h).1,h.env.data.pad_pos]
  have hs := arr_rep_setup hw hok hp
  obtain ⟨hexp,_,_,_,_,hrf⟩ := hscale N (by omega) h.two
  have hQ := arr_rep_speed_meas (n:=0) hs (8*logScale N^2)
  haveI : IsProbabilityMeasure (RepulsiveChaos.markLaw F.E.f (L.I.from' b)) :=
    (hμ F N _ h).2.2.2
  let μ := productLaw F.E.f (L.I.from' b) N
  haveI : IsProbabilityMeasure μ := by
    change IsProbabilityMeasure (Measure.pi fun _ : Fin N => RepulsiveChaos.markLaw F.E.f (L.I.from' b))
    infer_instance
  let ι := ↥R × ↥(shells F.E N)
  have hcard : (Fintype.card ι : ℝ) ≤ 256 * Real.log N ^ 2 := by
    simp only [ι,Fintype.card_prod,Fintype.card_coe,Nat.cast_mul]
    have hcard := tcl_shells_card F.E N (by omega) h.env.beta
    exact (mul_le_mul hR hcard (Nat.cast_nonneg _) (by linarith)).trans_eq (by ring)
  have hpoly : (Fintype.card ι : ℝ) ≤ (N:ℝ)^10 := by
    have hn' : (3:ℝ) ≤ N := by exact_mod_cast (show 3 ≤ N by omega)
    have hk : 256 ≤ (N:ℝ)^8 := le_trans (by norm_num : (256:ℝ) ≤ 3^8)
      (pow_le_pow_left₀ (by norm_num) hn' _)
    have hu' : Real.log N ≤ (N:ℝ) := by linarith [Real.log_le_sub_one_of_pos hn]
    exact hcard.trans ((mul_le_mul hk (pow_le_pow_left₀ (by linarith) hu' _) (sq_nonneg _)
      (by positivity)).trans_eq (by ring))
  let Q (r : ℝ) (X : Config N) (w : Fin 2 → Phase) :=
    arr_rep_speed F L b (n:=0) (4*logScale N^2) w ∧ r ≤ g X w
  let Q' (r : ℝ) (X : Config N) (w : Fin 2 → Phase) :=
    arr_rep_speed F L b (n:=0) (8*logScale N^2) w ∧ ENNReal.ofReal r ≤ ENNReal.ofReal (H X w)
  let W (p : ι) (e : Fin 2 → Fin N) (Z : Config N) :=
    (∀ i, e i ∉ J) ∧ Fine F L b Z (ypos F L b Z) κ p.2.val (Icc L.I.b L.T') (e 0) (e 1) ∧
      Q p.1.val Z (fun i => Z (e i))
  let Y (p : ι) := D*(p.2.val/scRf N)^2*(M/p.1.val)
  obtain ⟨G,hG,hgood⟩ := hclass N μ (by omega) ι hpoly hcard W Y (by
    intro p
    have hpr := hr _ p.1.property
    refine ⟨by unfold Y; positivity,?_⟩
    refine hprobe F N L b (by omega) h
      ⟨hok.start,hok.order.trans (hok.suffix.trans hok.stop)⟩ hok.order hok.suffix hok.stop
      J (Q p.1.val) (Q' p.1.val) ?_ ?_ ?_ (M/p.1.val) (div_nonneg hM hpr.le)
      (out_o_mark hm _ hpr) p.2.val
      (tut_shell_mem F.E N _ p.2.property (tut_ratio_le F.E.β h.env.beta N (by omega)).2.1)
    · exact (hQ.preimage measurable_snd).inter
        (measurableSet_le measurable_const hm.2.1.ennreal_ofReal)
    · intro X Y he
      unfold Q'
      rw [hm.2.2.1 X Y he]
    intro X w ξ hξ hw
    refine ⟨?_,?_⟩
    · have hn₁ : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
      have hB : scBf N ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn₁ (by norm_num [eta])
      have hU : scBf N/4 ≤ 2*logScale N^2 := by nlinarith [st_logScale_one h.two]
      have hshift := arr_visit_speed_shift P Bs T pad Cf cf _ h hexp hrf
        (2*logScale N^2) hU w ξ hξ (hw.1.trans_eq (by ring))
      exact hshift.trans_eq (by ring)
    · exact ENNReal.ofReal_le_ofReal (hw.2.trans (hshift X w ξ hξ)))
  refine ⟨G,hG,?_⟩
  intro Z hZ
  obtain ⟨O,hO,hO',_⟩ := hgood Z hZ
  have hp : 0 ≤ likelihoodScale N := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hle : Real.log N ≤ l^(m+1) :=
    hu.trans (by rw [pow_succ]; exact le_mul_of_one_le_left (by linarith) (one_le_pow₀ hl))
  refine ⟨O,hO.trans ?_,?_⟩
  · have hu' : (Real.log N)^m ≤ l^(m+1) :=
      (pow_le_pow_left₀ (by linarith) hu _).trans (pow_le_pow_right₀ hl (by omega))
    change _ ≤ 512*(C+C*D)*l^(m+1)*_
    have hle' : C ≤ 512*(C+C*D) := by nlinarith
    gcongr
  intro z hz S havoid hf d hdeg
  have hε : 0 < F.E.ε N := Real.rpow_pos_of_pos hn _
  have hz₀ := hε.trans_le hz.1
  obtain ⟨z',hz',hz₁,hz₂⟩ := tut_shell F.E N hε z hz
  let w (e : Fin 2 → Fin N) := g Z fun j => Z (e j)
  let K := C*(D*(z'/scRf N)^2*M)*d
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine (arr_positive_sum S R w _ K (by positivity : 0 ≤ ((N:ℝ)^10)⁻¹) hK
    (fun _ he => (hr _ he).le) (fun e he hw => hcover _ ⟨hw,(hf e he).2.2.2⟩) ?_).trans ?_
  · intro x hx
    let R' := S.filter fun e => x ≤ w e
    have hsub : R' ⊆ S := Finset.filter_subset _ _

    have hcount := hO' (⟨x,hx⟩,⟨z',hz'⟩) R' (fun e he i => (havoid e (hsub he) i).1)
      (by
        intro e he
        obtain ⟨hi,hfine,hspeed,_⟩ := hf e (hsub he)
        exact ⟨hi,(fun i => (havoid e (hsub he) i).2),
          (tut_shell_fine F N L b Z κ hκ.le _ z z' hz₀ _ hz₁ hz₂ _ _).1 hfine,
          hspeed,(Finset.mem_filter.mp he).2⟩) d
      (fun v => le_trans (Finset.card_le_card (Finset.filter_subset_filter _ hsub)) (hdeg v))
    have hx' := hr x hx
    refine (mul_le_mul_of_nonneg_left hcount hx'.le).trans_eq ?_
    change x*(C*(D*(z'/scRf N)^2*(M/x))*d) = C*(D*(z'/scRf N)^2*M)*d
    field_simp [hx'.ne']
  apply add_le_add le_rfl
  have hr₀ : 0 ≤ scRf N := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hz'₀ := hz₀.le.trans hz₁
  have hR₀ := hR.trans (mul_le_mul_of_nonneg_left hle (by norm_num))
  change 2*R.card*(C*(D*(z'/scRf N)^2*M)*d) ≤ 512*(C+C*D)*l^(m+1)*(z/scRf N)^2*M*d
  calc
    _ ≤ 2*(64*l^(m+1))*(C*(D*(2*z/scRf N)^2*M)*d) := by gcongr
    _ = 512*(C*D)*l^(m+1)*(z/scRf N)^2*M*d := by ring
    _ ≤ _ := by gcongr; linarith

end ChaosF.Proofs
