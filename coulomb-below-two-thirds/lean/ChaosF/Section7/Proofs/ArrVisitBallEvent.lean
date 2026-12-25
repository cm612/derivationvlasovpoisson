module

public import ChaosF.Section7.Proofs.ArrVisitBallTail
public import ChaosF.Section7.Proofs.ArrVisitGrid
public import ChaosF.Section7.Proofs.ArrBatchTest
public import ChaosF.Section7.Proofs.PthScales
public import ChaosF.Section7.Proofs.OutFarMesh
public import ChaosF.Section5.Proofs.LightGrid
public import ChaosF.Section5.Proofs.LightPositionTail
public import ChaosF.Section4.Proofs.TestedAnd

/-! # A common event for disjoint visits from any receiver ball -/

@[expose] public section

namespace ChaosF.Proofs

open Set S5 S6 S7 MeasureTheory Classical
open scoped ENNReal

private theorem arr_visit_light_mesh {N : ℕ} (hN : 2 ≤ N) (L : Restart N)
    (hlevel : L.Outer ∨ L.InnerL) : lightMesh N ≤ L.I.h := by
  have hn : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  rcases hlevel with ho | hi
  · rw [ho.1]
    exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num [eta])
  · rw [hi.1]
    exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num [eta])

theorem arr_visit_ball_event (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ)
    (T pad Cf cf κ a : ℝ) (hκ : 1 ≤ κ) (ha : 0 < a) (Cl : ℝ) (ml : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ m N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (L : Restart N) (b : Bool),
      N₀ ≤ N → F.Setup (L.I.from' b) P Bs T pad Cf cf N → L.Ok F (Cl*logScale N^ml) →
      ∃ G : Set (Config N), SampleGood a 1 (productLaw F.E.f (L.I.from' b) N) G ∧
        ∀ Z ∈ G, ∃ O : Finset (Fin N), (O.card:ℝ) ≤ C*logScale N^m*likelihoodScale N ∧
          ∀ z ∈ Icc (F.E.ε N) (scRho N), ∀ x : Pos, ∀ k : ℕ, ∀ M : Fin k → Fin 2 → Fin N,
            Function.Injective (Function.uncurry M) →
            (∀ e, (∀ i, M e i ∉ O) ∧
              Fine F L b Z (ypos F L b Z) κ z (Icc L.I.b L.T') (M e 0) (M e 1) ∧
              ‖(Z (M e 0)).1-x‖ ≤ logScale N^3*L.I.h ∧
              spd F L b Z (M e 0) (M e 1) ≤ 4*logScale N^2) →
            (k:ℝ) ≤ C*logScale N^m*(1+N*L.I.h^3*(N*scTau N*z^2)) := by
  by_cases hpos : 0 < Cf ∧ 0 < cf
  · obtain ⟨D,hD,N₁,htail⟩ := arr_visit_ball_tail P hP Bs T pad Cf cf κ (by linarith)
    obtain ⟨B,hB,N₂,hbatch⟩ := arr_batch_test (a+2) D (by linarith) hD 17 45 2
    obtain ⟨J,hJ,N₃,hgrid⟩ := arr_visit_grid
    obtain ⟨E,hE,N₄,hlight⟩ := light_position_event T pad Cf cf (a+1) hpos.1 hpos.2 (by linarith)
    obtain ⟨N₅,hunion⟩ := out_mesh_good (a+1) 10
    obtain ⟨N₆,hbox⟩ := pth_log_small 2 2 3 (by norm_num)
    let C := E + J*B + 4*B
    refine ⟨C,by dsimp [C]; positivity,20,2+N₁+N₂+N₃+N₄+N₅+N₆,?_⟩
    intro F N L b hN h hok
    let s := L.I.from' b
    let μ := productLaw F.E.f s N
    let l := logScale N
    let p := likelihoodScale N
    have hn : 2 ≤ N := by omega
    have hl : 1 ≤ l := st_logScale_one hn
    have hp : 1 ≤ p := Real.one_le_rpow
      (by exact_mod_cast (show 1 ≤ N by omega)) (by norm_num [eta])
    have hsmall := hbox N (by omega)
    have hn₀ : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hbox' : l^3+l^2 ≤ (N:ℝ)^2 := by
      rw [Real.rpow_two] at hsmall
      have hh := (div_le_iff₀ (sq_pos_of_pos hn₀)).mp hsmall
      have hl' : l^2 ≤ l^3 := pow_le_pow_right₀ hl (by omega)
      change 2*l^3 ≤ (1/2)*(N:ℝ)^2 at hh
      linarith only [hh,hl',sq_nonneg (N:ℝ)]
    have hh : 0 ≤ L.I.h := (light_mesh_pos N hn).le.trans (arr_visit_light_mesh hn L hok.level)
    have hh₁ : L.I.h ≤ 1 := by
      have hn₁ : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
      rcases hok.level with he | he
      · rw [he.1]; exact Real.rpow_le_one_of_one_le_of_nonpos hn₁ (by norm_num [eta])
      · rw [he.1]; exact Real.rpow_le_one_of_one_le_of_nonpos hn₁ (by norm_num [eta])
    have hτ : 0 ≤ scTau N := Real.rpow_nonneg (Nat.cast_nonneg _) _
    let Y (z : ℝ) := 1+N*L.I.h^3*(N*scTau N*z^2)
    let Q (z : ℝ) (Z : Config N) (x : Pos) (q : Fin 2 → Fin N) :=
      Fine F L b Z (ypos F L b Z) κ z (Icc L.I.b L.T') (q 0) (q 1) ∧
      ‖(Z (q 0)).1-x‖ ≤ 2*l^3*L.I.h ∧ spd F L b Z (q 0) (q 1) ≤ 4*l^2
    obtain ⟨K,hK,hK',hparam,hcover⟩ := hgrid N (by omega) hn F.E h.env.beta
    let R := K.image Prod.fst
    have hRcard : (R.card:ℝ) ≤ K.card := Nat.cast_le.mpr Finset.card_image_le
    have hR (r : ℝ) (hr : r ∈ R) : r ∈ Icc (F.E.ε N) (scRho N) := by
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hr
      exact (hparam q hq).1
    have hbatch' (r : ℝ) (hr : r ∈ R) := hbatch N (by omega) hn (Y r)
      (by dsimp [Y]; exact le_add_of_nonneg_right (by positivity)) Pos (lightGrid N) (by exact_mod_cast light_grid_card N hn) μ (Q r)
      (fun A _ t => htail F N L b (by omega) h
        ⟨hok.start,hok.order.trans (hok.suffix.trans hok.stop)⟩ hok.order hok.suffix hok.stop hh r
        (hR r hr) A t)
    choose G hG hgood using hbatch'
    obtain ⟨H,hH,hH'⟩ := hunion N (by omega) R (hRcard.trans hK') μ (fun _ => μ)
      (fun _ => id) (fun r => if hr : r ∈ R then G r hr else univ)
      (fun _ _ => MeasurePreserving.id μ) (fun r hr => by simpa only [dite_eq_left hr,add_assoc,one_add_one_eq_two] using hG r hr)
    have hs : s ∈ Icc 0 T := by rw [← h.time]; exact ⟨h.ok.start.trans h.mem.1,h.mem.2.trans h.ok.stop⟩
    obtain ⟨H₀,hH₀,hH₀'⟩ := hlight F.E.f (by rw [← h.time]; exact h.env.data) N (by omega) hn s hs
    refine ⟨H ∩ H₀,⟨hH.1.inter hH₀.1,?_⟩,?_⟩
    · change μ (H ∩ H₀)ᶜ ≤ _
      rw [compl_inter,one_mul]
      refine (measure_union_le _ _).trans ?_
      have ha' : μ Hᶜ + μ H₀ᶜ ≤ ENNReal.ofReal (Real.exp (-(a+1)*p)) +
          ENNReal.ofReal (Real.exp (-(a+1)*p)) := by
        simpa only [one_mul] using add_le_add hH.2 hH₀.2
      exact ha'.trans (confidence_two le_rfl hp)
    · intro Z hZ
      have hhG (r : ℝ) (hr : r ∈ R) : Z ∈ G r hr := by
        simpa only [id_eq,dite_eq_left hr] using hH' Z hZ.1 r hr
      have hb' (r : ℝ) (hr : r ∈ R) := hgood r hr Z (hhG r hr)
      choose O hO hvisit using hb'
      let O₀ := Finset.univ.filter fun i => l^2 < ‖(Z i).1‖
      let O₁ := R.attach.biUnion fun r => O r r.property
      refine ⟨O₀ ∪ O₁,?_ ,?_⟩
      · have hc₁ : (O₁.card:ℝ) ≤ R.card*(B*l^18*p) := by
          calc
            _ ≤ ∑ r ∈ R.attach, ((O r r.property).card:ℝ) := by
              exact_mod_cast (Finset.card_biUnion_le (s := R.attach) (t := fun r => O r r.property))
            _ ≤ ∑ _r ∈ R.attach, B*l^18*p := Finset.sum_le_sum fun r _ => hO r r.property
            _ = _ := by simp [nsmul_eq_mul]
        have hc₀ : (O₀.card:ℝ) ≤ E*p := hH₀' Z hZ.2
        have hu : ( (O₀ ∪ O₁).card : ℝ) ≤ O₀.card+O₁.card := by
          exact_mod_cast Finset.card_union_le O₀ O₁
        have hO₁ : (O₁.card:ℝ) ≤ J*B*l^20*p := hc₁.trans (by
          calc
            _ ≤ (J*l^2)*(B*l^18*p) := by gcongr; exact hRcard.trans hK
            _ = J*B*l^20*p := by ring)
        refine hu.trans ((add_le_add hc₀ hO₁).trans ?_)
        have hm : 1 ≤ l^20 := one_le_pow₀ hl
        have he := mul_le_mul_of_nonneg_left hm hE.le
        change E*p + J*B*l^20*p ≤ C*l^20*p
        dsimp [C]
        nlinarith [mul_le_mul_of_nonneg_right he (show 0 ≤ p by linarith),
          show 0 ≤ 4*B*l^20*p by positivity]
      · intro z hz x k M hM he
        by_cases hk : k = 0
        · rw [hk,Nat.cast_zero]
          dsimp [C,Y,l]
          positivity
        have hfirst : 0 < k := Nat.pos_of_ne_zero hk
        have hnon (e : Fin k) : ‖(Z (M e 0)).1‖ ≤ l^2 := by
          by_contra! hh'
          exact (he e).1 0 (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh'⟩))
        have hx : ‖x‖ ≤ (N:ℝ)^2 := by
          let e : Fin k := ⟨0,hfirst⟩
          have ht := norm_sub_le (Z (M e 0)).1 ((Z (M e 0)).1-x)
          rw [sub_sub_cancel] at ht
          have hdist := (he e).2.2.1
          exact (ht.trans (add_le_add (hnon e) (hdist.trans (mul_le_of_le_one_right (by positivity) hh₁)))).trans
            (by linarith only [hbox'])
        obtain ⟨y,hy,hxy⟩ := light_grid_cover N hn x hx
        have hBf : scBf N ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos
          (by exact_mod_cast (show 1 ≤ N by omega) : (1:ℝ) ≤ N) (by norm_num [eta])
        have hvs : scBf N/2 ≤ 4*l^2 := by nlinarith [sq_nonneg (l-1)]
        obtain ⟨q,hq,hzq,hqz,_,_⟩ := hcover z hz _ ⟨hvs,le_rfl⟩
        let r := q.1
        have hr : r ∈ R := Finset.mem_image.mpr ⟨q,hq,rfl⟩
        have hlen : lightMesh N ≤ l^3*L.I.h :=
          (arr_visit_light_mesh hn L hok.level).trans (le_mul_of_one_le_left hh (one_le_pow₀ hl))
        have habove := hvisit r hr y hy k M hM (by
          intro e
          obtain ⟨havoid,hfine,hpos',hv⟩ := he e
          obtain ⟨hne,hfast,t,ht,htx⟩ := hfine
          refine ⟨⟨⟨hne,hfast,t,ht,htx.trans (mul_le_mul_of_nonneg_left hzq (by linarith))⟩,?_,hv⟩,?_⟩
          · have ht' := norm_add_le ((Z (M e 0)).1-x) (x-y)
            rw [sub_add_sub_cancel] at ht'
            change ‖(Z (M e 0)).1-x‖ ≤ l^3*L.I.h at hpos'
            exact ht'.trans (by linarith only [hpos',hxy,hlen])
          · intro i hi
            exact havoid i (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
              ⟨⟨r,hr⟩,Finset.mem_attach _ _,hi⟩)))
        have hz₀ : 0 ≤ z := (Real.rpow_nonneg (Nat.cast_nonneg _) _ : 0 ≤ F.E.ε N).trans hz.1
        have hY : Y r ≤ 4*Y z := by
          have hsq : r^2 ≤ 4*z^2 := (pow_le_pow_left₀ (hz₀.trans hzq) hqz 2).trans_eq (by ring)
          have hm := mul_le_mul_of_nonneg_left hsq (show 0 ≤ (N:ℝ)*L.I.h^3*(N*scTau N) by positivity)
          dsimp [Y]
          nlinarith
        refine habove.trans ((mul_le_mul_of_nonneg_left hY (by positivity)).trans ?_)
        calc
          B*l^18*(4*Y z) = (4*B)*l^18*Y z := by ring
          _ ≤ C*l^20*Y z := by
            have hCB : 4*B ≤ C := by dsimp [C]; linarith [show 0 ≤ J*B by positivity]
            have hl' : l^18 ≤ l^20 := pow_le_pow_right₀ hl (by omega)
            change _ ≤ _
            gcongr
  · exact ⟨1,one_pos,0,0,fun F _ _ _ _ h => (hpos ⟨h.env.data.C_pos,h.env.data.c_pos⟩).elim⟩

end ChaosF.Proofs
