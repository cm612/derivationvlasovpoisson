module

public import ChaosF.Gen.DensBasicE
public import ChaosF.Section7.Proofs.OutSmallBallTail
public import ChaosF.Section7.Proofs.OutSmallBallMean
public import ChaosF.Section7.Proofs.ArrBatchTest
public import ChaosF.Section7.Proofs.PthScales
public import ChaosF.Section5.Proofs.LightGrid
public import ChaosF.Section5.Proofs.LightPositionTail
public import ChaosF.Section4.Proofs.TestedAnd
public import ChaosF.Section4.Proofs.PrcMeas
public import ChaosF.Section4.Proofs.MissPath

/-! # A shared deletion set for small-pair matchings in receiver balls -/

@[expose] public section

namespace ChaosF.Proofs

open Set S5 S7 MeasureTheory Classical
open scoped ENNReal

private theorem out_small_ball_tuple_meas {N : ℕ} {E : Env} {pad Cf cf : ℝ}
    (hE : E.Good pad Cf cf) (I : Step N) (ht : I.InTime E.T) (b : Bool)
    (A : Finset Pos) (H V : ℝ) :
    MeasurableSet {w : Fin 2 → Phase | (∃ x∈A, ‖(w 0).1-x‖ ≤ H) ∧
      ‖(w 0).2‖ ≤ V ∧ ‖(w 1).2‖ ≤ V ∧ Small E I b (w 0) (w 1)} := by
  have h₀ : Measurable (fun w : Fin 2 → Phase => w 0) := measurable_pi_apply 0
  have h₁ : Measurable (fun w : Fin 2 → Phase => w 1) := measurable_pi_apply 1
  have hpos : MeasurableSet {w : Fin 2 → Phase | ∃ x∈A, ‖(w 0).1-x‖ ≤ H} := by
    rw [show {w : Fin 2 → Phase | ∃ x∈A, ‖(w 0).1-x‖ ≤ H} =
      ⋃ x ∈ A, {w : Fin 2 → Phase | ‖(w 0).1-x‖ ≤ H} from by ext w; simp]
    exact A.measurableSet_biUnion fun _ _ =>
      measurableSet_le (h₀.fst.sub measurable_const).norm measurable_const
  have hpr := (prc_pr_measurable hE I ht b).comp (h₀.prodMk h₁)
  exact hpos.inter ((measurableSet_le h₀.snd.norm measurable_const).inter
    ((measurableSet_le h₁.snd.norm measurable_const).inter (measurableSet_le hpr measurable_const)))

theorem out_small_ball_batch (T pad Cf cf a : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ I : Step N, I.Scales → I.d = scd1 N → I.InTime T → ∀ back,
      ∃ G : Set (Config N), SampleGood a 1 (productLaw E.f (I.from' back) N) G ∧
        ∀ Z ∈ G, ∃ D : Finset (Fin N), (D.card : ℝ) ≤ C * logScale N ^ 14 * likelihoodScale N ∧
          ∀ x : Pos, ∀ k : ℕ, ∀ M : Fin k → Fin 2 → Fin N, Function.Injective (Function.uncurry M) →
            (∀ e, (∀ j, M e j ∉ D ∧ ‖(Z (M e j)).2‖ ≤ logScale N^2) ∧
              Small E I back (Z (M e 0)) (Z (M e 1)) ∧
              ‖(Z (M e 0)).1-x‖ ≤ logScale N^3*I.h) → (k : ℝ) ≤ C*logScale N^14 := by
  by_cases hpos : 0 < Cf ∧ 0 < cf
  · obtain ⟨B,hB,N₁,hmean⟩ := out_small_ball_mean T pad Cf cf
    obtain ⟨C,hC,N₂,hbatch⟩ := arr_batch_test (a+1) B (by linarith) hB 13 45 2
    obtain ⟨D,hD,N₃,hlight⟩ := light_position_event T pad Cf cf (a+1) hpos.1 hpos.2 (by linarith)
    obtain ⟨N₄,hbox⟩ := pth_log_small 2 2 3 (by norm_num)
    refine ⟨C+D,add_pos hC hD,N₁+N₂+N₃+N₄,?_⟩
    intro E hE hT N hN hn I hI hd ht b
    let s := I.from' b
    let μ := RepulsiveChaos.markLaw E.f s
    let P := productLaw E.f s N
    let l := logScale N
    let p := likelihoodScale N
    have hl : 1 ≤ l := st_logScale_one hn
    have hp : 1 ≤ p := Real.one_le_rpow
      (by exact_mod_cast (show 1 ≤ N by omega)) (by norm_num [eta])
    have ht' : I.InTime E.T := hT ▸ ht
    have hs' : s ∈ Icc 0 T := by
      obtain ⟨h₁,h₂⟩ := miss_from_mem ht b
      exact ⟨ht.start.trans h₁,h₂.trans ht.stop⟩
    have hsp : s ∈ paddedWindow E.T pad := miss_padded hE ht' (miss_from_mem ht' b)
    have : IsProbabilityMeasure μ := (dns_markLaw_facts hE.data.toDensData s hsp).1
    let U (A : Finset Pos) := {w : Fin 2 → Phase | (∃ x∈A, ‖(w 0).1-x‖ ≤ 2*l^3*I.h) ∧
      ‖(w 0).2‖ ≤ l^2 ∧ ‖(w 1).2‖ ≤ l^2 ∧ Small E I b (w 0) (w 1)}
    let Q (Z : Config N) (x : Pos) (m : Fin 2 → Fin N) :=
      (∀ j, ‖(Z (m j)).2‖ ≤ l^2) ∧ Small E I b (Z (m 0)) (Z (m 1)) ∧
        ‖(Z (m 0)).1-x‖ ≤ 2*l^3*I.h
    have htest (A : Finset Pos) (_ : A ⊆ lightGrid N) (t : ℕ) :
        P {Z | ∃ M : Fin t → Fin 2 → Fin N, Function.Injective (Function.uncurry M) ∧
          ∀ e, ∃ x ∈ A, Q Z x (M e)} ≤ ENNReal.ofReal ((B*l^13*A.card*1)^t/t.factorial) := by
      rw [mul_one]
      refine (measure_mono ?_).trans
        (out_small_tail (by decide : 0 < 2) μ (U A) (out_small_ball_tuple_meas hE I ht' b A _ _)
          (B*l^13*A.card) (by positivity) (hmean E hE hT N (by omega) hn I hI hd ht b A) t)
      rintro Z ⟨M,hM,hm⟩
      refine ⟨M,hM,?_⟩
      intro e
      obtain ⟨x,hx,hs,hsmall,hclose⟩ := hm e
      exact ⟨⟨x,hx,hclose⟩,hs 0,hs 1,hsmall⟩
    obtain ⟨G,hG,hG'⟩ := hbatch N (by omega) hn 1 le_rfl Pos (lightGrid N)
      (by exact_mod_cast light_grid_card N hn) P Q htest
    obtain ⟨J,hJ,hJ'⟩ := hlight E.f (by rw [← hT]; exact hE.data) N (by omega) hn s hs'
    refine ⟨G ∩ J,⟨hG.1.inter hJ.1,?_⟩,?_⟩
    · rw [compl_inter,one_mul]
      refine (measure_union_le _ _).trans ?_
      have hh : P Gᶜ + P Jᶜ ≤ ENNReal.ofReal (Real.exp (-(a+1)*p)) +
          ENNReal.ofReal (Real.exp (-(a+1)*p)) := by
        simpa only [one_mul] using add_le_add hG.2 hJ.2
      exact hh.trans (confidence_two le_rfl hp)
    · intro Z hZ
      obtain ⟨O,hO,hvis⟩ := hG' Z hZ.1
      let R := Finset.univ.filter fun i => l^2 < ‖(Z i).1‖
      refine ⟨O ∪ R,?_,?_⟩
      · have hu : ((O ∪ R).card:ℝ) ≤ O.card+R.card := by
          exact_mod_cast Finset.card_union_le O R
        have hr : (R.card:ℝ) ≤ D*p := hJ' Z hZ.2
        refine hu.trans ((add_le_add hO hr).trans ?_)
        change C*l^14*p+D*p ≤ (C+D)*l^14*p
        have hm : 1 ≤ l^14 := one_le_pow₀ hl
        calc
          _ ≤ C*l^14*p + D*l^14*p := by
            gcongr
            exact le_mul_of_one_le_right hD.le hm
          _ = _ := by ring
      · intro x k M hM he
        by_cases hk : k = 0
        · rw [hk,Nat.cast_zero]; positivity
        have h₀ : 0 < k := Nat.pos_of_ne_zero hk
        obtain ⟨hh,hh₁,_,_,_⟩ := miss_step_scales I hn hI
        have hL' : lightMesh N ≤ I.h := by
          have hn₁ : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
          rcases hI with hs | hs | hs <;> rw [hs.1] <;>
            exact Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num [eta])
        have hN₀ : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
        have hbox' : l^2+l^3 ≤ (N:ℝ)^2 := by
          have hboxN := hbox N (by omega)
          rw [Real.rpow_two] at hboxN
          have hbig := (div_le_iff₀ (sq_pos_of_pos hN₀)).mp hboxN
          change 2*l^3 ≤ (1/2)*(N:ℝ)^2 at hbig
          have h₂ : l^2 ≤ l^3 := pow_le_pow_right₀ hl (by omega)
          linarith only [hbig,h₂,sq_nonneg (N:ℝ)]
        have hx : ‖x‖ ≤ (N:ℝ)^2 := by
          let e : Fin k := ⟨0,h₀⟩
          have hZ' : ‖(Z (M e 0)).1‖ ≤ l^2 := by
            by_contra! hn'
            exact ((he e).1 0).1 (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn'⟩))
          have htri := norm_sub_le (Z (M e 0)).1 ((Z (M e 0)).1-x)
          rw [sub_sub_cancel] at htri
          have hdist := (he e).2.2
          exact (htri.trans (add_le_add hZ' (hdist.trans
            (mul_le_of_le_one_right (by positivity) hh₁)))).trans hbox'
        obtain ⟨y,hy,hxy⟩ := light_grid_cover N hn x hx
        have hmesh := hL'.trans (le_mul_of_one_le_left hh.le (one_le_pow₀ (n := 3) hl))
        have hk' := hvis y hy k M hM (by
          intro e
          obtain ⟨hkeep,hsmall,hclose⟩ := he e
          refine ⟨⟨fun j => (hkeep j).2,hsmall,?_⟩,fun j hj =>
            (hkeep j).1 (Finset.mem_union_left _ hj)⟩
          have htri := norm_add_le ((Z (M e 0)).1-x) (x-y)
          rw [sub_add_sub_cancel] at htri
          change ‖(Z (M e 0)).1-x‖ ≤ l^3*I.h at hclose
          exact htri.trans (by linarith only [hclose,hxy,hmesh]))
        refine hk'.trans ?_
        change C*l^14*1 ≤ (C+D)*l^14
        rw [mul_one]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hD.le) (by positivity)
  · exact ⟨1,one_pos,0,fun E hE => (hpos ⟨hE.data.C_pos,hE.data.c_pos⟩).elim⟩

end ChaosF.Proofs
