module

public import ChaosF.Section7.Proofs.PdtB

/-! # The inner path data from the step list, the array tests, the annulus and the touched labels -/

@[expose] public section

namespace ChaosF.Proofs

open Classical S6 S7 Set MeasureTheory

theorem pdt_path_data_inner (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (χ : ℝ → ℝ)
    (a₀ : ℝ) (ha₀ : 0 < a₀) (r : RunConst)
    (hlist : ∀ a : ℝ, 0 < a → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ m m₁ mt N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      Tested (N := N) E a mt fun Z te => ∀ R : Run N, R.Valid E Z te pad Cf cf r → ∀ j < nSteps (innerLen T N) te,
        ∃ S₀ : Finset (Fin N), StepList (R.inner E Z te j) E χ Z c (C * logScale N ^ m) m₁ S₀)
    (htests : ∀ κ a : ℝ, 1 ≤ κ → 0 < a →
      OnArray P Bs T pad Cf cf a fun F L back Z Λ Λ₁ c S₀ S => ArrTests F L χ back Z (ypos F L back Z) κ Λ Λ₁ c S₀ S)
    (hann : ∀ a : ℝ, 0 < a → ∃ C : ℝ, 0 < C ∧ ∃ m N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ I : Step N, I.Scales → I.InTime T → ∀ back,
      ∃ G : Set (Config N), SampleGood a 1 (productLaw E.f (I.from' back) N) G ∧ ∀ Z ∈ G, ∀ D : Finset (Fin N),
        ((Dᶜ.filter fun i => ∃ k ∈ D, ∃ u ∈ Icc I.a I.b, ‖(I.path E back u (Z i)).1 - (I.path E back u (Z k)).1‖ < dPlus I.h N).card : ℝ) ≤ C * logScale N ^ m * (likelihoodScale N + ∑ k ∈ D, (1 + ‖(Z k).2‖)))
    (htouch : ∀ a : ℝ, 0 < a → ∃ C : ℝ, 0 < C ∧ ∃ m mt N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      Tested (N := N) E a mt fun Z te => ∀ R : Run N, R.Valid E Z te pad Cf cf r → ∀ j < nSteps (innerLen T N) te,
        (((R.inner E Z te j).touched Z).card : ℝ) ≤ C * logScale N ^ m * pPlus (scH N) N) :
    ∃ c₀ Cl : ℝ, 0 < c₀ ∧ ∃ ml m₁ : ℕ, ∀ κ ≥ (1 : ℝ), ∀ (Ct : ℝ) (mt : ℕ), ∃ c₁ C₁ : ℝ, 0 < c₁ ∧ ∃ m₂ k N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ Kt KR : Pos → Pos, IsSmoothed Bs (E.K N) (scRho N) Kt → IsTrunc Bs (scRf N) KR → Tested (N := N) E a₀ k fun Z te => ∀ R : Run N, R.Valid E Z te pad Cf cf r → ∀ j < nSteps (innerLen T N) te,
        let F : Pred := ⟨E, Kt, KR, P, startOf (avgLen E.T N) (j / nInner E.T N / nAvg E.T N), endOf (avgLen E.T N) te (j / nInner E.T N / nAvg E.T N)⟩
        let L : Restart N := ⟨R.inner E Z te j, endOf (outerLen E.T N) te (j / nInner E.T N), sch1 N, scH N, inMark (R.inner E Z te j).a (R.inner E Z te j).b⟩
        (∀ back, F.Setup (L.I.from' back) P Bs T pad Cf cf N) ∧ L.InnerL ∧
          ∃ S₀ S : Finset (Fin N), PathData F L Z (fun _ _ => 0) χ κ c₀ c₁ (Cl * logScale N ^ ml) (Ct * logScale N ^ mt) (C₁ * logScale N ^ m₂) m₁ S₀ S := by
  obtain ⟨c₀, Cs, hc₀, hCs, ms, m₁, mts, Ns, hL⟩ := hlist (a₀ + 2) (by linarith)
  obtain ⟨Cu, hCu, mu', mtu, Nu, hU⟩ := htouch (a₀ + 2) (by linarith)
  obtain ⟨Cn, hCn, mn, Nn, hAn⟩ := hann (a₀ + 3) (by linarith)
  let Cl := Cs + Cu + 1
  let ml := max ms mu'
  have hCl : 1 ≤ Cl := by simp only [Cl]; linarith
  have hCl0 : 0 ≤ Cl := zero_le_one.trans hCl
  refine ⟨c₀, Cl, hc₀, ml, m₁, ?_⟩
  intro κ hκ Ct mt
  obtain ⟨Ca, ca, hCa, hca, ma, Na, hArr⟩ := htests κ (a₀ + 3) hκ (by linarith) Cl ml Ct mt
  let X := Cl + 2 * Ca + 2 * Cn * (1 + Cl)
  let C₁ := Cl + Ca + 5 * X
  let m₂ := ml + ma + mn + 2
  refine ⟨ca, C₁, hca, m₂, max (max mts mtu + 1) 16 + 1, ?_⟩
  by_cases hT : 0 < T
  swap
  · exact ⟨0, fun E hE hET => absurd (hET ▸ hE.data.T_pos) hT⟩
  obtain ⟨Np, hpart⟩ := partition_lengths_proof T hT
  obtain ⟨Nf, hfam⟩ := tested_of_family_proof (a₀ + 1) 16
  refine ⟨max (max (max Ns Nu) (max Nn Na)) (max (max Np Nf) (max ⌈T⌉₊ 3)), ?_⟩
  intro E hE hET N hN hN2 Kt KR hKt hKR
  have hN3 : 3 ≤ N := by omega
  have hTN : T ≤ N := (Nat.le_ceil T).trans (by exact_mod_cast (show ⌈T⌉₊ ≤ N by omega))
  obtain ⟨_, hnI, hnA, _, hOm, hIm, hAm, _, hOeq⟩ := hpart N (by omega)
  have hn0 : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hH : 0 < scH N := powScale_pos _ (by omega)
  have hl0 : 0 < innerLen T N := lt_of_lt_of_le (by linarith) hIm.1
  have hp1 : 1 ≤ likelihoodScale N := pdt_p_one hN2
  have hlog : 1 ≤ logScale N := pdt_logScale_one hN2
  have hlog0 : 0 ≤ logScale N := zero_le_one.trans hlog
  have hd0 : 0 ≤ scd N := by unfold scd powScale; positivity
  have hmono (C : ℝ) (m m' : ℕ) (hC : 0 ≤ C) (hm : m ≤ m') (C' : ℝ) (hCC : C ≤ C') :
      C * logScale N ^ m ≤ C' * logScale N ^ m' :=
    mul_le_mul hCC (pow_le_pow_right₀ hlog hm) (pow_nonneg hlog0 _) (hC.trans hCC)
  have htimes (te : ℝ) (hte : te ∈ obsMesh E.T N) (j : ℕ) (hj : j < nSteps (innerLen T N) te) :
      let α := startOf (avgLen T N) (j / nInner T N / nAvg T N)
      let θ := endOf (avgLen T N) te (j / nInner T N / nAvg T N)
      let a := startOf (innerLen T N) j
      let b := endOf (innerLen T N) te j
      let T' := endOf (outerLen T N) te (j / nInner T N)
      0 ≤ α ∧ α ≤ a ∧ a ≤ b ∧ b ≤ T' ∧ T' ≤ θ ∧ θ ≤ T ∧ b - a ≤ scH N ∧ T' - a ≤ sch1 N ∧
        θ - α ≤ scTau N := by
    have hte' : 0 ≤ te ∧ te ≤ T := by
      obtain ⟨n, hn⟩ := hte
      rw [hn, hET]
      exact ⟨le_min hT.le (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hn0.le _)), min_le_left _ _⟩
    have h := pdt_times (T := T) (te := te) (N := N) (j := j) hN2 hnI hnA hl0 hIm.2 hOm.2 hAm.2 hOeq hte'.1 hj
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
    exact ⟨h1, h2, h3, h4, h5, h6.trans hte'.2, h7, h8, h9⟩
  have hsetup (te : ℝ) (hte : te ∈ obsMesh E.T N) (j : ℕ) (hj : j < nSteps (innerLen T N) te)
      (s : ℝ) (hs : s ∈ Icc (startOf (innerLen T N) j) (endOf (innerLen T N) te j)) :
      (pdt_F P E Kt KR N te j).Setup s P Bs T pad Cf cf N := by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := htimes te hte j hj
    refine ⟨hE, hET, rfl, ?_, ?_, hN2⟩
    · refine ⟨hKt, hKR, ?_, ?_, ?_, ?_⟩ <;> simp only [pdt_F, hET]
      · exact h1
      · exact h2.trans (h3.trans (h4.trans h5))
      · exact h6
      · exact h9
    · simp only [pdt_F, hET]
      exact ⟨h2.trans hs.1, hs.2.trans (h4.trans h5)⟩
  have hok (te : ℝ) (hte : te ∈ obsMesh E.T N) (j : ℕ) (hj : j < nSteps (innerLen T N) te)
      (J : Finset (Fin N)) (Pa : ℝ) (hPa : likelihoodScale N ≤ Pa ∧ Pa ≤ Cl * logScale N ^ ml * pPlus (scH N) N) :
      Restart.Ok (N := N) ⟨⟨startOf (innerLen E.T N) j, endOf (innerLen E.T N) te j, scH N, scd N, J, Pa⟩,
        endOf (outerLen E.T N) te (j / nInner E.T N), sch1 N, scH N,
        inMark (startOf (innerLen E.T N) j) (endOf (innerLen E.T N) te j)⟩ (pdt_F P E Kt KR N te j)
        (Cl * logScale N ^ ml) := by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := htimes te hte j hj
    rw [hET]
    have hm := pdt_mark_ok _ _ (scH N) h3 hH.le
    refine ⟨Or.inr ⟨rfl, rfl, rfl, rfl⟩, ?_, h3, h7, h4, ?_, h8, hPa, hm.1, hm.2.1, hm.2.2.1, hm.2.2.2⟩
    · simpa only [pdt_F, hET] using h2
    · simpa only [pdt_F, hET] using h5
  have hstart (te : ℝ) (hte : te ∈ obsMesh E.T N) (j : ℕ) (hj : j < nSteps (innerLen T N) te) (back : Bool) :
      (pdt_L E N te j).I.from' back ∈ Icc (startOf (innerLen T N) j) (endOf (innerLen T N) te j) := by
    have h3 := (htimes te hte j hj).2.2.1
    cases back <;> simp [pdt_L, Step.from', hET, h3]
  have hInTime (te : ℝ) (hte : te ∈ obsMesh E.T N) (j : ℕ) (hj : j < nSteps (innerLen T N) te) :
      (pdt_L E N te j).I.InTime T := by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := htimes te hte j hj
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [pdt_L, hET]
    · exact h1.trans h2
    · exact h3
    · exact h4.trans (h5.trans h6)
    · exact h7
  let k := fdiffInnerGrid T N
  let te' : k → ℝ := fun x => x.1.1.1
  let j' : k → ℕ := fun x => x.1.1.2
  let good : k → Prop := fun x => te' x ∈ obsMesh E.T N ∧ j' x < nSteps (innerLen T N) (te' x)
  let st : k → ℝ := fun x => (pdt_L E N (te' x) (j' x)).I.from' x.1.2
  let Q : (x : k) → Config N → Prop := fun x Z =>
    (∀ S₀ : Finset (Fin N), (pdt_L E N (te' x) (j' x)).I.Prices E x.1.2 (Cl * logScale N ^ ml) S₀ Z →
      (∀ i, ∑ l ∈ S₀.erase i, min 1 ((pdt_L E N (te' x) (j' x)).I.Bker E x.1.2 (scd N) (Z i) (Z l)) ≤ Cl * logScale N ^ ml) →
        ∃ O : Finset (Fin N), (O.card : ℝ) ≤ Ca * logScale N ^ ma * likelihoodScale N ∧ ∀ S ⊆ S₀ \ O,
          ArrTests (pdt_F P E Kt KR N (te' x) (j' x)) (pdt_L E N (te' x) (j' x)) χ x.1.2 Z
            (ypos (pdt_F P E Kt KR N (te' x) (j' x)) (pdt_L E N (te' x) (j' x)) x.1.2 Z) κ
            (Ct * logScale N ^ mt) (Ca * logScale N ^ ma) ca S₀ S) ∧
    ∀ D : Finset (Fin N), ((Dᶜ.filter fun i => ∃ k ∈ D, ∃ u ∈ Icc (pdt_L E N (te' x) (j' x)).I.a (pdt_L E N (te' x) (j' x)).I.b,
      ‖((pdt_L E N (te' x) (j' x)).I.path E x.1.2 u (Z i)).1 - ((pdt_L E N (te' x) (j' x)).I.path E x.1.2 u (Z k)).1‖ < dPlus (scH N) N).card : ℝ) ≤
        Cn * logScale N ^ mn * (likelihoodScale N + ∑ k ∈ D, (1 + ‖(Z k).2‖))
  have hex : ∀ x : k, ∃ G : Set (Config N), ∃ s' : ℝ, s' ∈ Icc 0 E.T ∧ SampleGood (a₀ + 2) 1 (productLaw E.f s' N) G ∧
      (good x → s' = st x ∧ ∀ Z ∈ G, Q x Z) := by
    intro x
    by_cases hg : good x
    · obtain ⟨hte, hj⟩ := hg
      have hs := hstart _ hte _ hj x.1.2
      have hSet := hsetup _ hte _ hj _ hs
      have hPa : likelihoodScale N ≤ likelihoodScale N ∧ likelihoodScale N ≤ Cl * logScale N ^ ml * pPlus (scH N) N := by
        refine ⟨le_rfl, (pdt_pPlus_ge (scH N) N hH.le).trans (le_mul_of_one_le_left ?_ ?_)⟩
        · exact (zero_le_one.trans hp1).trans (pdt_pPlus_ge (scH N) N hH.le)
        · exact one_le_mul_of_one_le_of_one_le hCl (one_le_pow₀ hlog)
      obtain ⟨G₁, hG₁, h₁⟩ := hArr (pdt_F P E Kt KR N (te' x) (j' x)) N (pdt_L E N (te' x) (j' x)) x.1.2
        (by omega) hSet (hok _ hte _ hj ∅ _ hPa)
      have hsc : (pdt_L E N (te' x) (j' x)).I.Scales := Or.inl ⟨rfl, rfl⟩
      obtain ⟨G₂, hG₂, h₂⟩ := hAn E hE hET N (by omega) hN2 _ hsc (hInTime _ hte _ hj) x.1.2
      refine ⟨G₁ ∩ G₂, st x, ?_, ?_, fun _ => ⟨rfl, fun Z hZ => ⟨h₁ Z hZ.1, h₂ Z hZ.2⟩⟩⟩
      · have h := (hSet.mem)
        exact ⟨hSet.ok.start.trans h.1, h.2.trans hSet.ok.stop⟩
      · refine ⟨hG₁.1.inter hG₂.1, ?_⟩
        rw [Set.compl_inter, one_mul]
        have e₁ := hG₁.2
        have e₂ := hG₂.2
        rw [one_mul] at e₁ e₂
        exact (measure_union_le _ _).trans ((add_le_add e₁ e₂).trans
          (confidence_two (by linarith) hp1))
    · refine ⟨univ, 0, ⟨le_rfl, hE.data.T_pos.le⟩, ⟨MeasurableSet.univ, by simp⟩, fun h => absurd h hg⟩
  choose G s' h1 h2 h3 using hex
  have hcard : (Fintype.card k : ℝ) ≤ (N : ℝ) ^ 16 := by
    rw [Fintype.card_coe]
    exact fdiff_inner_grid_card T N hN3 hT hTN hIm.1
  have h2' : ∀ x, SampleGood (a₀ + 1 + 1) 1 (productLaw E.f (s' x) N) (G x) := fun x => by
    have he : a₀ + 1 + 1 = a₀ + 2 := by ring
    rw [he]
    exact h2 x
  have hFam : Tested (N := N) E (a₀ + 1) 16 (fun Z te => ∀ j < nSteps (innerLen T N) te, ∀ back : Bool,
      ∃ x : k, te' x = te ∧ j' x = j ∧ x.1.2 = back ∧ Q x (Z (st x))) := by
    refine hfam E N (by omega) hN2 k hcard s' G (fun x => ⟨h1 x, h2' x⟩) _ ?_
    intro te hte Z _ hZ j hj back
    have hmem := fdiff_inner_grid_mem T hN2 hT hl0 te (hET ▸ hte) j hj back
    let x : k := ⟨((te, j), back), hmem⟩
    have hg : good x := ⟨hte, hj⟩
    obtain ⟨e, hb⟩ := h3 x hg
    have hle : st x ≤ te := by
      have hs := (hstart te hte j hj back).2
      exact hs.trans (min_le_right _ _)
    have := hZ x (e ▸ hle)
    rw [e] at this
    exact ⟨x, rfl, rfl, rfl, hb _ this⟩
  have hBoth := tested_and_proof hN2 (a := a₀ + 1) (a' := a₀ + 2) (by linarith)
    (hL E hE hET N (by omega) hN2) (hU E hE hET N (by omega) hN2) hp1
  have hAll := tested_and_proof hN2 (a := a₀) (a' := a₀ + 1) le_rfl hBoth hFam hp1
  refine pdt_tested_mono hAll ?_
  intro te hte Z hsol ⟨⟨hQL, hQU⟩, hQF⟩ R hR j hj F L
  have hj' : j < nSteps (innerLen T N) te := hj
  obtain ⟨hα, hαa, hab, hbT', hT'θ, hθ, hbh, hT'a, hθα⟩ := htimes te hte j hj
  obtain ⟨S₀, hS₀⟩ := hQL R hR j hj
  have htou := hQU R hR j hj
  have hIa : (R.inner E Z te j).a = startOf (innerLen T N) j := by rw [← hET]; rfl
  have hIb : (R.inner E Z te j).b = endOf (innerLen T N) te j := by rw [← hET]; rfl
  have hPdef : (R.inner E Z te j).P = likelihoodScale N + ((R.inner E Z te j).touched Z).card := rfl
  have hPp : likelihoodScale N ≤ (R.inner E Z te j).P := by
    rw [hPdef]; exact le_add_of_nonneg_right (Nat.cast_nonneg _)
  have hP0 : 0 ≤ (R.inner E Z te j).P := (zero_le_one.trans hp1).trans hPp
  have hpp : likelihoodScale N ≤ pPlus (scH N) N := pdt_pPlus_ge _ _ hH.le
  have hpp0 : 0 ≤ pPlus (scH N) N := (zero_le_one.trans hp1).trans hpp
  have hPub : (R.inner E Z te j).P ≤ Cl * logScale N ^ ml * pPlus (scH N) N := by
    rw [hPdef]
    have h1' : (1:ℝ) ≤ logScale N ^ ml := one_le_pow₀ hlog
    have h2'' : Cu * logScale N ^ mu' ≤ Cu * logScale N ^ ml := hmono Cu mu' ml hCu.le (le_max_right _ _) Cu le_rfl
    refine (add_le_add hpp (htou.trans (mul_le_mul_of_nonneg_right h2'' hpp0))).trans ?_
    have h3' : 1 + Cu * logScale N ^ ml ≤ Cl * logScale N ^ ml := by
      have : (1:ℝ) ≤ (Cs + 1) * logScale N ^ ml :=
        one_le_mul_of_one_le_of_one_le (by linarith) h1'
      simp only [Cl]
      linear_combination this
    refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right h3' hpp0)
    ring
  have hsetupZ : ∀ back, F.Setup (L.I.from' back) P Bs T pad Cf cf N := by
    intro back
    rw [show L.I.from' back = (pdt_L E N te j).I.from' back by cases back <;> rfl]
    exact hsetup te hte j hj _ (hstart te hte j hj back)
  refine ⟨hsetupZ, ⟨rfl, rfl, rfl, rfl⟩, ?_⟩
  have hlistm : StepList L.I E χ Z c₀ (Cl * logScale N ^ ml) m₁ S₀ :=
    pdt_list_mono hS₀ (hmono Cs ms ml hCs.le (le_max_left _ _) Cl (by simp only [Cl]; linarith))
      hH.le hP0 hd0
  have hfs (back : Bool) : L.I.from' back = (pdt_L E N te j).I.from' back := by cases back <;> rfl
  have hstmem (back : Bool) : L.I.from' back ∈ Icc L.I.a L.I.b := by
    change L.I.from' back ∈ Icc (R.inner E Z te j).a (R.inner E Z te j).b
    rw [hfs, hIa, hIb]
    exact hstart te hte j hj back
  have hO : ∀ back : Bool, ∃ O B : Finset (Fin N), (O.card : ℝ) ≤ Ca * logScale N ^ ma * likelihoodScale N ∧
      (B.card : ℝ) ≤ Cn * logScale N ^ mn * (likelihoodScale N + ∑ k ∈ S₀ᶜ, (1 + ‖(Z (L.I.from' back) k).2‖)) ∧
      (∀ S ⊆ S₀ \ O, ArrTests F L χ back (Z (L.I.from' back))
        (ypos F L back (Z (L.I.from' back))) κ (Ct * logScale N ^ mt) (Ca * logScale N ^ ma) ca S₀ S) ∧
      ∀ i ∈ S₀, i ∉ B → ∀ k, k ∉ S₀ → ∀ u ∈ Icc L.I.a L.I.b,
        dPlus L.I.h N ≤ ‖(L.I.ref E Z back u i).1 - (L.I.ref E Z back u k).1‖ := by
    intro back
    obtain ⟨x, hxt, hxj, hxb, hq⟩ := hQF j hj back
    obtain ⟨⟨⟨xte, xj⟩, xb⟩, hxm⟩ := x
    change xte = te at hxt
    change xj = j at hxj
    change xb = back at hxb
    subst hxt hxj hxb
    have hZst : Z ((pdt_L E N xte xj).I.from' xb) = Z (L.I.from' xb) := by rw [hfs]
    change (_ ∧ _) at hq
    obtain ⟨hq1, hq2⟩ := hq
    change (∀ S₀ : Finset (Fin N), (pdt_L E N xte xj).I.Prices E xb (Cl * logScale N ^ ml) S₀ (Z ((pdt_L E N xte xj).I.from' xb)) → _) at hq1
    have hprices : (pdt_L E N xte xj).I.Prices E xb (Cl * logScale N ^ ml) S₀ (Z ((pdt_L E N xte xj).I.from' xb)) := by
      rw [hZst]
      have h := hlistm.prices xb
      have hha : (pdt_L E N xte xj).I.a = L.I.a := by
        change startOf (innerLen E.T N) xj = (R.inner E Z xte xj).a
        rw [hIa, hET]
      have hhb : (pdt_L E N xte xj).I.b = L.I.b := by
        change endOf (innerLen E.T N) xte xj = (R.inner E Z xte xj).b
        rw [hIb, hET]
      refine pdt_prices_congr ?_ ?_ ?_ ?_ xb h <;> first | exact hha.symm | exact hhb.symm | rfl
    have hpr := hq1 S₀ hprices (fun i => by
      have h := hlistm.capped xb i
      rw [hZst]
      refine le_of_eq_of_le (Finset.sum_congr rfl fun l _ => ?_) h
      have := pdt_Bker_congr (N := N) (E := E) (I := (pdt_L E N xte xj).I) (I' := L.I)
        (by change startOf (innerLen E.T N) xj = (R.inner E Z xte xj).a; rw [hIa, hET])
        (by change endOf (innerLen E.T N) xte xj = (R.inner E Z xte xj).b; rw [hIb, hET])
        rfl xb (scd N) (Z (L.I.from' xb) i) (Z (L.I.from' xb) l)
      rw [this]
      rfl)
    obtain ⟨O, hOc, hOt⟩ := hpr
    have hha : (pdt_L E N xte xj).I.a = L.I.a := by
      change startOf (innerLen E.T N) xj = (R.inner E Z xte xj).a
      rw [hIa, hET]
    have hhb : (pdt_L E N xte xj).I.b = L.I.b := by
      change endOf (innerLen E.T N) xte xj = (R.inner E Z xte xj).b
      rw [hIb, hET]
    have hB := hq2 S₀ᶜ
    rw [compl_compl, hZst] at hB
    refine ⟨O, _, hOc, hB, fun S hS => ?_, fun i hi hiB k hk u hu => ?_⟩
    · have h := hOt S hS
      rw [hZst] at h
      exact pdt_arr_congr (F := F) (L := pdt_L E N xte xj) (L' := L) hha.symm hhb.symm rfl rfl rfl rfl rfl rfl h
    · have hn : ¬ ∃ k ∈ S₀ᶜ, ∃ u ∈ Icc (pdt_L E N xte xj).I.a (pdt_L E N xte xj).I.b,
          ‖((pdt_L E N xte xj).I.path E xb u (Z (L.I.from' xb) i)).1 - ((pdt_L E N xte xj).I.path E xb u (Z (L.I.from' xb) k)).1‖ < dPlus (scH N) N :=
        fun h => hiB (Finset.mem_filter.mpr ⟨hi, h⟩)
      simp only [not_exists, not_and, not_lt] at hn
      have h := hn k (Finset.mem_compl.mpr hk) u (by rw [hha, hhb]; exact hu)
      have hfrom : (pdt_L E N xte xj).I.from' xb = L.I.from' xb := (hfs xb).symm
      unfold Step.path at h
      rw [hfrom] at h
      exact h
  choose O B hOc hBc hOt hBa using hO
  let D := O false ∪ O true ∪ B false ∪ B true
  let S := S₀ \ D
  have hsubS : ∀ back, S ⊆ S₀ \ O back := fun back i hi => by
    have h := Finset.mem_sdiff.mp hi
    refine Finset.mem_sdiff.mpr ⟨h.1, fun hm => h.2 ?_⟩
    simp only [D, Finset.mem_union]
    cases back
    · exact Or.inl (Or.inl (Or.inl hm))
    · exact Or.inl (Or.inl (Or.inr hm))
  set Pa := L.I.P with hPa_def
  have hPa0 : 0 ≤ Pa := hP0
  have hcontact := hlistm.contact
  have hS₀c : ((S₀ᶜ).card : ℝ) ≤ Cl * logScale N ^ ml * Pa := hcontact.list.missing
  have hsumD (back : Bool) : ∑ k ∈ S₀ᶜ, (1 + ‖(Z (L.I.from' back) k).2‖ + L.I.h⁻¹ * ∫ u in L.I.a..L.I.b, ‖(Z u k).2‖) ≤
      Cl * logScale N ^ ml * Pa := by
    refine le_trans (Finset.sum_le_sum fun k _ => ?_) hcontact.omitted
    have h1' := norm_nonneg (Z L.I.a k).2
    have h2'' := norm_nonneg (Z L.I.b k).2
    cases back
    · change 1 + ‖(Z L.I.a k).2‖ + _ ≤ _
      linarith
    · change 1 + ‖(Z L.I.b k).2‖ + _ ≤ _
      linarith
  have hint0 (k : Fin N) : 0 ≤ L.I.h⁻¹ * ∫ u in L.I.a..L.I.b, ‖(Z u k).2‖ :=
    mul_nonneg (inv_nonneg.mpr hH.le) (intervalIntegral.integral_nonneg (by
      change (R.inner E Z te j).a ≤ (R.inner E Z te j).b
      rw [hIa, hIb]; exact hab) fun _ _ => norm_nonneg _)
  have hpP : likelihoodScale N ≤ Pa := hPp
  let u := logScale N ^ m₂
  have hu1 : 1 ≤ u := one_le_pow₀ hlog
  have hu0 : 0 ≤ u := zero_le_one.trans hu1
  have hBb (back : Bool) : ((B back).card : ℝ) ≤ Cn * (1 + Cl) * logScale N ^ (mn + ml) * Pa := by
    refine (hBc back).trans ?_
    have h1' : ∑ k ∈ S₀ᶜ, (1 + ‖(Z (L.I.from' back) k).2‖) ≤ Cl * logScale N ^ ml * Pa :=
      (Finset.sum_le_sum fun k _ => le_add_of_nonneg_right (hint0 k)).trans (hsumD back)
    have h2'' : likelihoodScale N + ∑ k ∈ S₀ᶜ, (1 + ‖(Z (L.I.from' back) k).2‖) ≤ (1 + Cl) * logScale N ^ ml * Pa := by
      have h3' : Pa ≤ logScale N ^ ml * Pa := le_mul_of_one_le_left hPa0 (one_le_pow₀ hlog)
      linear_combination h1' + hpP + h3'
    refine (mul_le_mul_of_nonneg_left h2'' (mul_nonneg hCn.le (pow_nonneg hlog0 _))).trans_eq ?_
    rw [pow_add]; ring
  have hOb (back : Bool) : ((O back).card : ℝ) ≤ Ca * logScale N ^ ma * Pa :=
    (hOc back).trans (mul_le_mul_of_nonneg_left hpP (mul_nonneg hCa.le (pow_nonneg hlog0 _)))
  have hDc : (D.card : ℝ) ≤ (2 * Ca + 2 * Cn * (1 + Cl)) * logScale N ^ (ml + ma + mn) * Pa := by
    have h1' : D.card ≤ (O false).card + (O true).card + (B false).card + (B true).card := by
      simp only [D]
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add_right
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _)
    have h2'' : (D.card : ℝ) ≤ (O false).card + (O true).card + (B false).card + (B true).card := by
      exact_mod_cast h1'
    have m1 : Ca * logScale N ^ ma * Pa ≤ Ca * logScale N ^ (ml + ma + mn) * Pa :=
      mul_le_mul_of_nonneg_right (hmono Ca ma _ hCa.le (by omega) Ca le_rfl) hPa0
    have hC' : 0 ≤ Cn * (1 + Cl) := mul_nonneg hCn.le (by linarith)
    have m2 : Cn * (1 + Cl) * logScale N ^ (mn + ml) * Pa ≤ Cn * (1 + Cl) * logScale N ^ (ml + ma + mn) * Pa :=
      mul_le_mul_of_nonneg_right (hmono _ _ _ hC' (by omega) _ le_rfl) hPa0
    linear_combination h2'' + hOb false + hOb true + hBb false + hBb true + 2 * m1 + 2 * m2
  have hX : 0 ≤ X := by
    simp only [X]
    have : 0 ≤ Cn * (1 + Cl) := mul_nonneg hCn.le (by linarith)
    linarith
  have hScompl : Sᶜ = S₀ᶜ ∪ (S₀ \ S) := by
    ext i
    have hsub : i ∈ S → i ∈ S₀ := fun h => (Finset.mem_sdiff.mp h).1
    simp only [Finset.mem_compl, Finset.mem_union, Finset.mem_sdiff]
    tauto
  have hdiff : ((S₀ \ S).card : ℝ) ≤ X * logScale N ^ (ml + ma + mn) * Pa := by
    have h1' : S₀ \ S ⊆ D := by
      intro i hi
      have h := Finset.mem_sdiff.mp hi
      by_contra hc
      exact h.2 (Finset.mem_sdiff.mpr ⟨h.1, hc⟩)
    refine (show ((S₀ \ S).card : ℝ) ≤ D.card by exact_mod_cast Finset.card_le_card h1').trans
      (hDc.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hlog0 _)) hPa0))
    simp only [X]; linarith
  have hS₀c' : Cl * logScale N ^ ml * Pa ≤ Cl * u * Pa :=
    mul_le_mul_of_nonneg_right (hmono Cl ml m₂ hCl0 (by omega) Cl le_rfl) hPa0
  have hdiff' : ((S₀ \ S).card : ℝ) ≤ X * u * Pa :=
    hdiff.trans (mul_le_mul_of_nonneg_right (hmono X _ m₂ hX (by omega) X le_rfl) hPa0)
  have huP : 0 ≤ u * Pa := mul_nonneg hu0 hPa0
  have hmissing : (Sᶜ.card : ℝ) ≤ C₁ * logScale N ^ m₂ * Pa := by
    have h1' : (Sᶜ.card : ℝ) ≤ (S₀ᶜ.card : ℝ) + (S₀ \ S).card := by
      rw [hScompl]; exact_mod_cast Finset.card_union_le _ _
    have h2'' : 0 ≤ Ca * (u * Pa) := mul_nonneg hCa.le huP
    have h3' : 0 ≤ X * (u * Pa) := mul_nonneg hX huP
    change (Sᶜ.card : ℝ) ≤ C₁ * u * Pa
    simp only [C₁]
    linear_combination h1' + hS₀c + hS₀c' + hdiff' + h2'' + 4 * h3'
  have homit (back : Bool) : ∑ k ∈ Sᶜ, (1 + ‖(Z (L.I.from' back) k).2‖ + L.I.h⁻¹ * ∫ u in L.I.a..L.I.b, ‖(Z u k).2‖) ≤
      C₁ * logScale N ^ m₂ * Pa := by
    have hdisj : Disjoint S₀ᶜ (S₀ \ S) := by
      rw [Finset.disjoint_left]
      intro i hi hj
      exact (Finset.mem_compl.mp hi) (Finset.mem_sdiff.mp hj).1
    rw [hScompl, Finset.sum_union hdisj]
    have hL2 : 1 ≤ logScale N ^ 2 := one_le_pow₀ hlog
    have hterm : ∀ k ∈ S₀ \ S, 1 + ‖(Z (L.I.from' back) k).2‖ + L.I.h⁻¹ * ∫ u in L.I.a..L.I.b, ‖(Z u k).2‖ ≤
        5 * logScale N ^ 2 := by
      intro k hk
      have hk₀ := (Finset.mem_sdiff.mp hk).1
      have hsp := hcontact.list.speed k hk₀
      have hle : L.I.a ≤ L.I.b := by
        change (R.inner E Z te j).a ≤ (R.inner E Z te j).b
        rw [hIa, hIb]; exact hab
      have h1' := hsp _ (hstmem back)
      have h2'' : ∫ u in L.I.a..L.I.b, ‖(Z u k).2‖ ≤ 2 * logScale N ^ 2 * L.I.h := by
        have h := intervalIntegral.norm_integral_le_of_norm_le_const (C := 2 * logScale N ^ 2)
          (f := fun u => ‖(Z u k).2‖) (a := L.I.a) (b := L.I.b) (fun u hu => by
            rw [norm_norm]
            rw [uIoc_of_le hle] at hu
            exact hsp u (Ioc_subset_Icc_self hu))
        have hlen : |L.I.b - L.I.a| ≤ L.I.h := by
          rw [abs_of_nonneg (sub_nonneg.mpr hle)]
          change (R.inner E Z te j).b - (R.inner E Z te j).a ≤ scH N
          rw [hIa, hIb]; exact hbh
        exact (le_abs_self _).trans ((Real.norm_eq_abs _) ▸ h.trans
          (mul_le_mul_of_nonneg_left hlen (by positivity)))
      have h3' : L.I.h⁻¹ * ∫ u in L.I.a..L.I.b, ‖(Z u k).2‖ ≤ 2 * logScale N ^ 2 := by
        refine (mul_le_mul_of_nonneg_left h2'' (inv_nonneg.mpr hH.le)).trans_eq ?_
        change (scH N)⁻¹ * (2 * logScale N ^ 2 * scH N) = _
        field_simp
      linarith
    have h5 : ∑ k ∈ S₀ \ S, (1 + ‖(Z (L.I.from' back) k).2‖ + L.I.h⁻¹ * ∫ u in L.I.a..L.I.b, ‖(Z u k).2‖) ≤
        5 * X * u * Pa := by
      refine (Finset.sum_le_card_nsmul _ _ _ hterm).trans ?_
      rw [nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right hdiff (by positivity)).trans ?_
      have he : logScale N ^ (ml + ma + mn) * logScale N ^ 2 = u := by
        simp only [u, m₂, pow_add]
      refine le_of_eq ?_
      rw [← he]; ring
    have h2'' : 0 ≤ Ca * (u * Pa) := mul_nonneg hCa.le huP
    change _ ≤ C₁ * u * Pa
    simp only [C₁]
    linear_combination hsumD back + hS₀c' + h5 + h2''
  have hΛ₁ : Ca * logScale N ^ ma ≤ C₁ * logScale N ^ m₂ :=
    hmono Ca ma m₂ hCa.le (by omega) C₁ (by simp only [C₁]; linarith)
  have hnotOuter : ¬ L.Outer := by
    intro h
    have h1' : scH N = sch1 N := h.1
    have h2'' : scH N < sch1 N := by
      unfold scH sch1 powScale
      exact Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast (show 1 < N by omega))
        (by norm_num [eta])
    exact h2''.ne h1'
  have hyv (back : Bool) : yv F L Z (fun _ _ => 0) back = ypos F L back (Z (L.I.from' back)) := by
    funext i j t
    simp [yv, dzQ, shiftQ]
  have hokZ : L.Ok F (Cl * logScale N ^ ml) :=
    hok te hte j hj (R.inner E Z te j).J (R.inner E Z te j).P ⟨hPp, hPub⟩
  refine ⟨S₀, S, hsol, hokZ, hlistm, fun back => ?_, hmissing, fun back i hi k hk u hu => ?_, homit,
    fun h => absurd h hnotOuter, fun h => absurd h hnotOuter, fun h => absurd h hnotOuter,
    fun i => continuousOn_const, fun i u _ => ?_⟩
  · rw [hyv]
    exact pdt_arr_mono (hOt back S (hsubS back)) hΛ₁ le_rfl hN2 hH.le hH.le
      (Real.rpow_nonneg hn0.le _) hd0
  · have h := Finset.mem_sdiff.mp hi
    refine hBa back i h.1 (fun hm => h.2 ?_) k hk u hu
    simp only [D, Finset.mem_union]
    cases back
    · exact Or.inl (Or.inr hm)
    · exact Or.inr hm
  · rw [norm_zero]
    exact mul_nonneg (Real.rpow_nonneg hn0.le _) (Real.rpow_nonneg hn0.le _)

end ChaosF.Proofs
