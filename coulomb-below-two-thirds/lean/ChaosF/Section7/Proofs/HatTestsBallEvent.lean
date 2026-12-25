module

public import ChaosF.Section7.Proofs.HatTestsBallTail
public import ChaosF.Section3.Proofs.SparseCells
public import ChaosF.Section7.Proofs.HatTestsBatch
public import ChaosF.Section5.Proofs.LightGrid
public import ChaosF.Section7.Proofs.ArrVisitGrid
public import ChaosF.Section7.Proofs.PthScales

/-! # A common deleted set for all translated launch balls -/

@[expose] public section
namespace ChaosF.Proofs
open Set S5 S6 S7 MeasureTheory Classical
open scoped ENNReal

set_option maxHeartbeats 800000 in
theorem hat_tests_ball_event (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ)
    (T pad Cf cf κ a Bc : ℝ) (mc : ℕ) (hκ : 0 < κ) (ha : 0 < a) (χ : ℝ → ℝ) (hχ : RadialCutoff χ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (L : Restart N),
      N₀ ≤ N → F.Setup L.I.a P Bs T pad Cf cf N → ∀ {Λ : ℝ}, OutRestart P F L Λ →
      ∃ G : Set (Config N × (Fin N → Pos)),
        (MeasurableSet G ∧ curJointLaw F N L.I.a Gᶜ ≤ ENNReal.ofReal (Real.exp (-a*likelihoodScale N))) ∧
        ∀ q ∈ G, ∃ O : Finset (Fin N), (O.card : ℝ) ≤ C*logScale N^20*likelihoodScale N ∧
          ∀ z ∈ Icc (F.E.ε N) (scRho N), ∀ x : Pos, ∀ k : ℕ, ∀ M : Fin k → Fin 2 → Fin N,
            Function.Injective (Function.uncurry M) →
            let Z := shift q.1 q.2
            let y i j t := ypos F L false Z i j t +
              if F.mult L.I.a Z i j = 0 then 0 else Qhat F L χ q.1 Z i j t
            (∀ e, (∀ i, M e i ∉ O) ∧ ‖(Z (M e 0)).1‖ ≤ logScale N^2 ∧
              hatRowOK F L ((250000/gz 2 N)*(Bc*logScale N^mc)) q.1 (M e 0) (M e 1) ∧
              spd F L false Z (M e 0) (M e 1) ≤ 4*logScale N^2 ∧
              Fine F L false Z y κ z (Icc L.I.b L.T') (M e 0) (M e 1) ∧
              ‖(Z (M e 0)).1-x‖ ≤ logScale N^3*L.I.h) →
            (k:ℝ) ≤ C*logScale N^20*(1+N*L.I.h^3*(N*scTau N*z^2)) := by
  obtain ⟨D,hD,N₁,htail⟩ := hat_tests_ball_tail P hP Bs T pad Cf cf κ Bc mc hκ χ hχ
  obtain ⟨B,hB,N₂,hbatch⟩ := hat_tests_batch_test (a+1) D (by linarith) hD 17 45 2
  obtain ⟨C,hC,N₃,hgrid⟩ := arr_visit_grid
  obtain ⟨N₄,hpoly⟩ := polynomial_paid_by_confidence 10 1 one_pos
  obtain ⟨N₅,hbox⟩ := pth_log_small 2 2 3 (by norm_num)
  let A := C*B+4*B
  have hA : 0 < A := by unfold A; positivity
  refine ⟨A,hA, N₁+N₂+N₃+N₄+N₅,?_⟩
  intro F N L hn h Λ hOut
  let Ω := Config N × (Fin N → Pos)
  let μ := curJointLaw F N L.I.a
  let l := logScale N
  let p := likelihoodScale N
  let R₀ := (250000/gz 2 N)*(Bc*logScale N^mc)
  let Z := fun q : Ω => shift q.1 q.2
  let y (q : Ω) i j t := ypos F L false (Z q) i j t +
    if F.mult L.I.a (Z q) i j = 0 then 0 else Qhat F L χ q.1 (Z q) i j t
  let Q (r : ℝ) (q : Ω) (x : Pos) (τ : Fin 2 → Fin N) :=
    ‖(Z q (τ 0)).1-x‖ ≤ 2*l^3*L.I.h ∧ hatRowOK F L R₀ q.1 (τ 0) (τ 1) ∧
    spd F L false (Z q) (τ 0) (τ 1) ≤ 4*l^2 ∧ Fine F L false (Z q) (y q) κ r (Icc L.I.b L.T') (τ 0) (τ 1)
  let Y (z : ℝ) := 1+N*L.I.h^3*(N*scTau N*z^2)
  have hN₀ : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N from lt_of_lt_of_le (by decide) h.two)
  have hN₁ : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1 ≤ N from le_trans (by decide) h.two)
  have hτ : 0 ≤ scTau N := Real.rpow_nonneg hN₀.le _
  have hl : 1 ≤ l := st_logScale_one h.two
  have hl0 : 0 ≤ l := by linarith
  have hp0 : 0 ≤ p := Real.rpow_nonneg hN₀.le _
  have hh : 0 ≤ L.I.h := by rw [hOut.2.1.1]; exact Real.rpow_nonneg hN₀.le _
  have hh₁ : L.I.h ≤ 1 := by
    rw [hOut.2.1.1]
    exact Real.rpow_le_one_of_one_le_of_nonpos hN₁ (by norm_num [eta])
  have hhMesh : lightMesh N ≤ L.I.h := by
    rw [hOut.2.1.1]
    exact Real.rpow_le_rpow_of_exponent_le hN₁ (by norm_num [eta])
  have hsmall := hbox N (by omega)
  have hbox' : l^3+l^2 ≤ (N:ℝ)^2 := by
    rw [Real.rpow_two] at hsmall
    have hh := (div_le_iff₀ (sq_pos_of_pos hN₀)).mp hsmall
    have hl' : l^2 ≤ l^3 := pow_le_pow_right₀ hl (by omega)
    change 2*l^3 ≤ (1/2)*(N:ℝ)^2 at hh
    linarith only [hh,hl',sq_nonneg (N:ℝ)]
  obtain ⟨K,hK,hK',hpar,hcover⟩ := hgrid N (by omega) h.two F.E h.env.beta
  let R := K.image Prod.fst
  have hRcard : (R.card:ℝ) ≤ K.card := Nat.cast_le.mpr Finset.card_image_le
  have hr (r : ℝ) (hr : r ∈ R) : r ∈ Icc (F.E.ε N) (scRho N) := by
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hr
    exact (hpar x hx).1
  have hG' (r : ℝ) (hr' : r ∈ R) := hbatch N (by omega) h.two (Y r)
    (by unfold Y; exact le_add_of_nonneg_right (by positivity)) Pos (lightGrid N) (by exact_mod_cast light_grid_card N h.two) Ω μ (Q r)
    (fun X _ k => htail F N L (by omega) h hOut r (hr r hr') X k)
  choose G hG hgood using hG'
  let Bad (r : ℝ) : Set Ω := if hr : r ∈ R then (G r hr)ᶜ else ∅
  let H := (⋃ r ∈ R, Bad r)ᶜ
  have hBad (r : ℝ) (hr : r ∈ R) : MeasurableSet (Bad r) := by
    simpa only [Bad,dite_eq_left hr] using (hG r hr).1.compl
  refine ⟨H,⟨(R.measurableSet_biUnion hBad).compl,?_⟩,?_⟩
  · change μ ((⋃ r ∈ R, Bad r)ᶜ)ᶜ ≤ _
    rw [compl_compl]
    calc
      _ ≤ ∑ r ∈ R, μ (Bad r) := measure_biUnion_finset_le _ _
      _ ≤ ∑ _r ∈ R, ENNReal.ofReal (Real.exp (-(a+1)*p)) := Finset.sum_le_sum fun r hr' =>
        by simpa only [Bad,dite_eq_left hr'] using (hG r hr').2
      _ = ENNReal.ofReal ((R.card:ℝ)*Real.exp (-(a+1)*p)) := by
        rw [Finset.sum_const,nsmul_eq_mul,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal (Real.exp p*Real.exp (-(a+1)*p)) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
          (hRcard.trans (hK'.trans (by simpa only [one_mul] using hpoly N (by omega)))) (Real.exp_nonneg _))
      _ = _ := by rw [← Real.exp_add]; congr 2; ring
  · intro q hq
    have hmem (r : ℝ) (hr : r ∈ R) : q ∈ G r hr := by
      by_contra hn
      exact hq (mem_iUnion.mpr ⟨r,mem_iUnion.mpr ⟨hr,by simpa only [Bad,dite_eq_left hr] using (show q ∈ (G r hr)ᶜ from hn)⟩⟩)
    choose O hO hvisit using fun r hr => hgood r hr q (hmem r hr)
    let O₁ := R.attach.biUnion fun r => O r r.property
    refine ⟨O₁,?_ ,?_⟩
    · calc
        (O₁.card:ℝ) ≤ ∑ r ∈ R.attach, ((O r r.property).card : ℝ) := by
          exact_mod_cast (Finset.card_biUnion_le (s := R.attach) (t := fun r => O r r.property))
        _ ≤ ∑ _r ∈ R.attach, B*l^18*p := Finset.sum_le_sum fun r _ => hO r r.property
        _ = R.card*(B*l^18*p) := by simp [nsmul_eq_mul]
        _ ≤ (C*l^2)*(B*l^18*p) := mul_le_mul_of_nonneg_right (hRcard.trans hK) (by positivity)
        _ = C*B*l^20*p := by ring
        _ ≤ _ := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity))
            hp0
    · intro z hz x k M hM Z' y' he
      by_cases hk : k = 0
      · rw [hk,Nat.cast_zero]
        positivity
      have hfirst : 0 < k := Nat.pos_of_ne_zero hk
      have hx : ‖x‖ ≤ (N:ℝ)^2 := by
        let e : Fin k := ⟨0,hfirst⟩
        have ht := norm_sub_le (Z' (M e 0)).1 ((Z' (M e 0)).1-x)
        rw [sub_sub_cancel] at ht
        have hdist := (he e).2.2.2.2.2
        exact (ht.trans (add_le_add (he e).2.1 (hdist.trans (mul_le_of_le_one_right (by positivity) hh₁)))).trans
          (by linarith only [hbox'])
      obtain ⟨w,hw,hxw⟩ := light_grid_cover N h.two x hx
      have hBf : scBf N ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN₁ (by norm_num [eta])
      have hvs : scBf N/2 ≤ 4*l^2 := by nlinarith [sq_nonneg (l-1)]
      obtain ⟨r,hr',hzr,hrz,_,_⟩ := hcover z hz _ ⟨hvs,le_rfl⟩
      have hr : r.1 ∈ R := Finset.mem_image.mpr ⟨r,hr',rfl⟩
      have hlen : lightMesh N ≤ l^3*L.I.h := hhMesh.trans (le_mul_of_one_le_left hh (one_le_pow₀ hl))
      have hk' := hvisit r.1 hr w hw k M hM (by
        intro e
        obtain ⟨havoid,_,hrow,hvel,hfine,hpos⟩ := he e
        have hsub : O r.1 hr ⊆ O₁ := fun i hi =>
          Finset.mem_biUnion.mpr ⟨⟨r.1,hr⟩,Finset.mem_attach _ _,hi⟩
        obtain ⟨hne,hfast,t,ht,hy⟩ := hfine
        have hpos' : ‖(Z' (M e 0)).1-w‖ ≤ 2*l^3*L.I.h := by
          rw [show (Z' (M e 0)).1-w = ((Z' (M e 0)).1-x)+(x-w) by abel]
          exact (norm_add_le _ _).trans (by linarith)
        exact ⟨⟨hpos',hrow,hvel,hne,hfast,t,ht,hy.trans (mul_le_mul_of_nonneg_left hzr hκ.le)⟩,
          fun i hi => havoid i (hsub hi)⟩)
      have hz0 : 0 < z := (show 0 < F.E.ε N from Real.rpow_pos_of_pos hN₀ _).trans_le hz.1
      have hr2 : r.1^2 ≤ 4*z^2 := (pow_le_pow_left₀ (hz0.le.trans hzr) hrz 2).trans_eq (by ring)
      have hY : Y r.1 ≤ 4*Y z := by
        unfold Y
        nlinarith [mul_le_mul_of_nonneg_left hr2
          (show 0 ≤ (N:ℝ)*L.I.h^3*((N:ℝ)*scTau N) by positivity)]
      have hlpow := pow_le_pow_right₀ hl (show 18 ≤ 20 by norm_num)
      change (k:ℝ) ≤ A*l^20*Y z
      exact hk'.trans (calc
        B*l^18*Y r.1 ≤ B*l^20*(4*Y z) := by gcongr
        _ = (4*B)*l^20*Y z := by ring
        _ ≤ A*l^20*Y z := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity)) (by unfold Y; positivity))

end ChaosF.Proofs
