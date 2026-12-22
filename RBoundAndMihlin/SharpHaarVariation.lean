import Mathlib

/-!
# The symbol of the averaged Haar projections and the variation of its reciprocal

The averaged Haar projection has the symbol `ψ(t) = sin⁴(πt/2) / (πt/2)²`.  Its reciprocal is
decreasing and then increasing on `[1/2, 1]`, with equal values at the two endpoints.
-/

open Set

namespace RBoundAndMihlin

/-- The symbol `ψ(t) = sin⁴(πt/2) / (πt/2)²` (with `ψ(0) = 0`). -/
noncomputable def haarSymbol (t : ℝ) : ℝ :=
  Real.sin (Real.pi * t / 2) ^ 4 / (Real.pi * t / 2) ^ 2

/-- The profile `u / sin² u`; its square at `u = πt/2` is `1/ψ(t)`. -/
noncomputable def profile (u : ℝ) : ℝ := u / Real.sin u ^ 2

theorem haarSymbol_neg (t : ℝ) : haarSymbol (-t) = haarSymbol t := by
  unfold haarSymbol
  rw [show Real.pi * -t / 2 = -(Real.pi * t / 2) by ring, Real.sin_neg]
  ring

theorem haarSymbol_zero : haarSymbol 0 = 0 := by simp [haarSymbol]

theorem inv_haarSymbol (t : ℝ) : (haarSymbol t)⁻¹ = profile (Real.pi * t / 2) ^ 2 := by
  unfold haarSymbol profile
  rw [inv_div]
  ring

theorem sin_pos_quarter {u : ℝ} (hu : u ∈ Icc (Real.pi / 4) (Real.pi / 2)) : 0 < Real.sin u :=
  Real.sin_pos_of_pos_of_lt_pi (by linarith [hu.1, Real.pi_pos]) (by linarith [hu.2, Real.pi_pos])

theorem haarSymbol_pos {t : ℝ} (ht : t ∈ Icc (1 / 2 : ℝ) 1) : 0 < haarSymbol t := by
  have hπ := Real.pi_pos
  have hs := sin_pos_quarter (u := Real.pi * t / 2)
    ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
  have : 0 < Real.pi * t / 2 := by have := ht.1; positivity
  unfold haarSymbol; positivity

theorem profile_endpoints : profile (Real.pi / 4) = Real.pi / 2 ∧
    profile (Real.pi / 2) = Real.pi / 2 := by
  constructor
  · have : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    rw [profile, Real.sin_pi_div_four, div_pow, this]; ring
  · simp [profile]

/-- There is exactly one critical point, the solution of `tan u = 2u`; the profile is strictly
decreasing before it and strictly increasing after it. -/
theorem profile_unimodal : ∃ m ∈ Ioo (Real.pi / 4) (Real.pi / 2),
    Real.sin m = 2 * m * Real.cos m ∧ StrictAntiOn profile (Icc (Real.pi / 4) m) ∧
      StrictMonoOn profile (Icc m (Real.pi / 2)) := by
  have hπ := Real.pi_pos
  have hπ3 := Real.pi_gt_three
  set h : ℝ → ℝ := fun u => Real.sin u - 2 * u * Real.cos u with hh
  have hd : ∀ u, HasDerivAt h (2 * u * Real.sin u - Real.cos u) u := by
    intro u
    have h1 := (Real.hasDerivAt_sin u).sub
      (((hasDerivAt_id u).const_mul 2).mul (Real.hasDerivAt_cos u))
    refine h1.congr_deriv ?_
    simp; ring
  have hc : Continuous h := by rw [hh]; fun_prop
  have hmono : StrictMonoOn h (Icc (Real.pi / 4) (Real.pi / 2)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hc.continuousOn fun u hu => ?_
    rw [interior_Icc] at hu
    rw [(hd u).deriv]
    have h1 : Real.sin (Real.pi / 4) < Real.sin u :=
      Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) hu.2.le hu.1
    have h2 : Real.cos u < Real.cos (Real.pi / 4) :=
      Real.cos_lt_cos_of_nonneg_of_le_pi_div_two (by linarith) hu.2.le hu.1
    rw [Real.sin_pi_div_four] at h1
    rw [Real.cos_pi_div_four] at h2
    have h3 : 1 < 2 * u := by linarith [hu.1]
    have h4 : 0 < Real.sin u := lt_trans (by positivity) h1
    nlinarith
  have h0 : h (Real.pi / 4) < 0 := by
    simp only [hh, Real.sin_pi_div_four, Real.cos_pi_div_four]
    have : 0 < Real.sqrt 2 := by positivity
    nlinarith
  have h1 : 0 < h (Real.pi / 2) := by simp [hh]
  obtain ⟨m, hm, hm0⟩ := intermediate_value_Ioo (by linarith) hc.continuousOn ⟨h0, h1⟩
  have hsub1 : Icc (Real.pi / 4) m ⊆ Icc (Real.pi / 4) (Real.pi / 2) :=
    Icc_subset_Icc le_rfl hm.2.le
  have hsub2 : Icc m (Real.pi / 2) ⊆ Icc (Real.pi / 4) (Real.pi / 2) :=
    Icc_subset_Icc hm.1.le le_rfl
  have hpd : ∀ u ∈ Icc (Real.pi / 4) (Real.pi / 2),
      HasDerivAt profile (h u / Real.sin u ^ 3) u := by
    intro u hu
    have hs := (sin_pos_quarter hu).ne'
    have := (hasDerivAt_id u).div ((Real.hasDerivAt_sin u).pow 2) (pow_ne_zero 2 hs)
    refine this.congr_deriv ?_
    simp only [hh, id]
    field_simp
    simp; ring
  have hpc : ContinuousOn profile (Icc (Real.pi / 4) (Real.pi / 2)) := fun u hu =>
    (hpd u hu).continuousAt.continuousWithinAt
  refine ⟨m, hm, by simp only [hh] at hm0; linarith, ?_, ?_⟩
  · refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (hpc.mono hsub1) fun u hu => ?_
    rw [interior_Icc] at hu
    have hu' : u ∈ Icc (Real.pi / 4) (Real.pi / 2) := hsub1 (Ioo_subset_Icc_self hu)
    rw [(hpd u hu').deriv]
    have : h u < 0 := hm0 ▸ hmono hu' (Ioo_subset_Icc_self hm) hu.2
    exact div_neg_of_neg_of_pos this (pow_pos (sin_pos_quarter hu') 3)
  · refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (hpc.mono hsub2) fun u hu => ?_
    rw [interior_Icc] at hu
    have hu' : u ∈ Icc (Real.pi / 4) (Real.pi / 2) := hsub2 (Ioo_subset_Icc_self hu)
    rw [(hpd u hu').deriv]
    have : 0 < h u := hm0 ▸ hmono (Ioo_subset_Icc_self hm) hu' hu.1
    exact div_pos this (pow_pos (sin_pos_quarter hu') 3)

/-- The variation of a function which decreases and then increases. -/
theorem eVariationOn_valley {f : ℝ → ℝ} {a m b : ℝ} (ham : a ≤ m) (hmb : m ≤ b)
    (h1 : AntitoneOn f (Icc a m)) (h2 : MonotoneOn f (Icc m b)) :
    eVariationOn f (Icc a b) = ENNReal.ofReal (f a - f m) + ENNReal.ofReal (f b - f m) := by
  have e1 : eVariationOn f (Icc a m) = ENNReal.ofReal (f a - f m) := by
    have hneg : eVariationOn (fun x => -f x) (Icc a m) = eVariationOn f (Icc a m) := by
      simp only [eVariationOn, edist_neg_neg]
    have := (h1.neg).eVariationOn_eq (left_mem_Icc.2 ham) (right_mem_Icc.2 ham)
    rw [inter_self] at this
    rw [← hneg]
    refine this.trans ?_
    congr 1; simp; ring
  have e2 := h2.eVariationOn_eq (left_mem_Icc.2 hmb) (right_mem_Icc.2 hmb)
  rw [inter_self] at e2
  have := eVariationOn.Icc_add_Icc f (s := univ) ham hmb (mem_univ m)
  simp only [univ_inter] at this
  rw [← this, e1, e2]

/-- **Exact variation** of the reciprocal symbol `1/ψ` on `[1/2, 1]`: it equals
`2 (π²/4 - 1/ψ(t₀))`, where `t₀` is the solution of `tan (πt/2) = πt` in `(1/2, 1)`, and both
endpoint values are `π²/4`. -/
theorem eVariationOn_inv_haarSymbol : ∃ t₀ ∈ Ioo (1 / 2 : ℝ) 1,
    Real.sin (Real.pi * t₀ / 2) = Real.pi * t₀ * Real.cos (Real.pi * t₀ / 2) ∧
    (haarSymbol (1 / 2))⁻¹ = Real.pi ^ 2 / 4 ∧ (haarSymbol 1)⁻¹ = Real.pi ^ 2 / 4 ∧
    eVariationOn (fun t => (haarSymbol t)⁻¹) (Icc (1 / 2) 1) =
      ENNReal.ofReal (2 * (Real.pi ^ 2 / 4 - (haarSymbol t₀)⁻¹)) := by
  have hπ := Real.pi_pos
  obtain ⟨m, hm, hcrit, hanti, hmono⟩ := profile_unimodal
  set t₀ := 2 * m / Real.pi with ht₀
  have hmt : Real.pi * t₀ / 2 = m := by rw [ht₀]; field_simp
  have h1 : 1 / 2 < t₀ := by rw [ht₀, lt_div_iff₀ hπ]; linarith [hm.1]
  have h2 : t₀ < 1 := by rw [ht₀, div_lt_one hπ]; linarith [hm.2]
  have hpos : ∀ u ∈ Icc (Real.pi / 4) (Real.pi / 2), 0 ≤ profile u := fun u hu =>
    div_nonneg (by linarith [hu.1]) (sq_nonneg _)
  have e1 : (haarSymbol (1 / 2))⁻¹ = Real.pi ^ 2 / 4 := by
    rw [inv_haarSymbol, show Real.pi * (1 / 2) / 2 = Real.pi / 4 by ring, profile_endpoints.1]
    ring
  have e2 : (haarSymbol 1)⁻¹ = Real.pi ^ 2 / 4 := by
    rw [inv_haarSymbol, mul_one, profile_endpoints.2]; ring
  refine ⟨t₀, ⟨h1, h2⟩, ?_, e1, e2, ?_⟩
  · rw [hmt, hcrit, ← hmt]; ring
  have ha : AntitoneOn (fun t => (haarSymbol t)⁻¹) (Icc (1 / 2) t₀) := by
    intro s hs t ht hst
    have hs' : Real.pi * s / 2 ∈ Icc (Real.pi / 4) m :=
      ⟨by nlinarith [hs.1], by rw [← hmt]; nlinarith [hs.2]⟩
    have ht' : Real.pi * t / 2 ∈ Icc (Real.pi / 4) m :=
      ⟨by nlinarith [ht.1], by rw [← hmt]; nlinarith [ht.2]⟩
    simp only [inv_haarSymbol]
    exact pow_le_pow_left₀ (hpos _ ⟨ht'.1, ht'.2.trans hm.2.le⟩)
      (hanti.antitoneOn hs' ht' (by nlinarith)) 2
  have hb : MonotoneOn (fun t => (haarSymbol t)⁻¹) (Icc t₀ 1) := by
    intro s hs t ht hst
    have hs' : Real.pi * s / 2 ∈ Icc m (Real.pi / 2) :=
      ⟨by rw [← hmt]; nlinarith [hs.1], by nlinarith [hs.2]⟩
    have ht' : Real.pi * t / 2 ∈ Icc m (Real.pi / 2) :=
      ⟨by rw [← hmt]; nlinarith [ht.1], by nlinarith [ht.2]⟩
    simp only [inv_haarSymbol]
    exact pow_le_pow_left₀ (hpos _ ⟨hm.1.le.trans hs'.1, hs'.2⟩)
      (hmono.monotoneOn hs' ht' (by nlinarith)) 2
  rw [eVariationOn_valley h1.le h2.le ha hb, e1, e2, ← ENNReal.ofReal_add]
  · congr 1; ring
  all_goals
    have := ha (left_mem_Icc.2 h1.le) (right_mem_Icc.2 h1.le) h1.le
    simp only [e1] at this
    linarith

/-- The third-order lower bound for the sine and the fourth-order upper bound for the cosine. -/
theorem cos_le_quartic {x : ℝ} (hx : 0 ≤ x) : Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have hs : ∀ y : ℝ, 0 ≤ y → y - y ^ 3 / 6 ≤ Real.sin y := by
    intro y hy
    have hd : ∀ z, HasDerivAt (fun z => Real.sin z - z + z ^ 3 / 6)
        (Real.cos z - 1 + z ^ 2 / 2) z := by
      intro z
      have := ((Real.hasDerivAt_sin z).sub (hasDerivAt_id z)).add
        (((hasDerivAt_id z).pow 3).div_const 6)
      refine this.congr_deriv ?_
      simp; ring
    have hm : MonotoneOn (fun z => Real.sin z - z + z ^ 3 / 6) (Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun z _ => (hd z).continuousAt.continuousWithinAt)
        (fun z _ => (hd z).differentiableAt.differentiableWithinAt) fun z _ => ?_
      rw [(hd z).deriv]; linarith [Real.one_sub_sq_div_two_le_cos (x := z)]
    have := hm (mem_Ici.2 le_rfl) (mem_Ici.2 hy) hy
    simp at this; linarith
  have hd : ∀ z, HasDerivAt (fun z => 1 - z ^ 2 / 2 + z ^ 4 / 24 - Real.cos z)
      (-z + z ^ 3 / 6 + Real.sin z) z := by
    intro z
    have := (((hasDerivAt_const z (1 : ℝ)).sub (((hasDerivAt_id z).pow 2).div_const 2)).add
      (((hasDerivAt_id z).pow 4).div_const 24)).sub (Real.hasDerivAt_cos z)
    refine this.congr_deriv ?_
    simp; ring
  have hm : MonotoneOn (fun z => 1 - z ^ 2 / 2 + z ^ 4 / 24 - Real.cos z) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun z _ => (hd z).continuousAt.continuousWithinAt)
      (fun z _ => (hd z).differentiableAt.differentiableWithinAt) fun z hz => ?_
    rw [interior_Ici] at hz
    rw [(hd z).deriv]; linarith [hs z (le_of_lt hz)]
  have := hm (mem_Ici.2 le_rfl) (mem_Ici.2 hx) hx
  simp at this; linarith

/-- A rational lower bound for the minimum of the profile. -/
theorem profile_ge {u : ℝ} (hu : u ∈ Icc (Real.pi / 4) (Real.pi / 2)) : 1.376 ≤ profile u := by
  have hπ1 := Real.pi_gt_d4
  have hπ2 := Real.pi_lt_d4
  rw [profile, le_div_iff₀ (pow_pos (sin_pos_quarter hu) 2)]
  set w := Real.pi - 2 * u with hw
  have hw0 : 0 ≤ w := by rw [hw]; linarith [hu.2]
  have hw1 : w ≤ 1.5708 := by rw [hw]; linarith [hu.1]
  have h1 : Real.sin u ^ 2 = (1 + Real.cos w) / 2 := by
    rw [hw, Real.cos_pi_sub, Real.cos_two_mul, Real.sin_sq]; ring
  have h2 := cos_le_quartic hw0
  have h3 : u = (Real.pi - w) / 2 := by rw [hw]; ring
  rw [h1, h3]
  have hs0 : 0 ≤ w ^ 2 := sq_nonneg w
  have key : 1.376 * (2 - w ^ 2 / 2 + w ^ 4 / 24) ≤ 3.1415 - w := by
    have chord : ∀ a b : ℝ, a ≤ w ^ 2 → w ^ 2 ≤ b → w ^ 4 ≤ (a + b) * w ^ 2 - a * b := by
      intro a b ha hb; nlinarith [mul_nonneg (sub_nonneg.2 ha) (sub_nonneg.2 hb)]
    rcases le_total w 0.6 with h | h
    · have := chord 0 0.36 hs0 (by nlinarith)
      nlinarith
    rcases le_total w 0.85 with h' | h'
    · have := chord 0.36 0.7225 (by nlinarith) (by nlinarith)
      nlinarith [sq_nonneg (w - 0.7988)]
    rcases le_total w 1 with h'' | h''
    · have := chord 0.7225 1 (by nlinarith) (by nlinarith)
      nlinarith [sq_nonneg (w - 0.8486)]
    · have := chord 1 2.4675 (by nlinarith) (by nlinarith)
      nlinarith [sq_nonneg (w - 1.022)]
  nlinarith

/-- The weight `1/ψ²`. -/
noncomputable def weight (t : ℝ) : ℝ := ((haarSymbol t)⁻¹) ^ 2

theorem weight_eq (t : ℝ) : weight t = profile (Real.pi * t / 2) ^ 4 := by
  rw [weight, inv_haarSymbol, ← pow_mul]

theorem weight_mul {t : ℝ} (ht : t ∈ Icc (1 / 2 : ℝ) 1) :
    weight t * (haarSymbol t * haarSymbol t) = 1 := by
  have := (haarSymbol_pos ht).ne'
  rw [weight]; field_simp

/-- A monotone majorant of the increments of `1/ψ²`, with total mass
`3 (π/2)⁴ - 2 min (1/ψ²) < 11.1`. -/
theorem exists_weight_majorant : ∃ G : ℝ → ℝ,
    (∀ s ∈ Icc (1 / 2 : ℝ) 1, ∀ t ∈ Icc (1 / 2 : ℝ) 1, s ≤ t →
      |weight t - weight s| ≤ G t - G s) ∧
    ∀ t ∈ Icc (1 / 2 : ℝ) 1, 0 ≤ weight t ∧ weight t + (G 1 - G t) ≤ 11.1 := by
  have hπ := Real.pi_pos
  obtain ⟨m, hm, -, hanti, hmono⟩ := profile_unimodal
  have hmem : ∀ t ∈ Icc (1 / 2 : ℝ) 1, Real.pi * t / 2 ∈ Icc (Real.pi / 4) (Real.pi / 2) :=
    fun t ht => ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
  have hge : ∀ t ∈ Icc (1 / 2 : ℝ) 1, 1.376 ≤ profile (Real.pi * t / 2) := fun t ht =>
    profile_ge (hmem t ht)
  have hmI : m ∈ Icc (Real.pi / 4) (Real.pi / 2) := Ioo_subset_Icc_self hm
  set μ := profile m ^ 4 with hμ
  have hμm : ∀ t ∈ Icc (1 / 2 : ℝ) 1, μ ≤ weight t := by
    intro t ht
    rw [weight_eq, hμ]
    refine pow_le_pow_left₀ (by linarith [profile_ge hmI]) ?_ 4
    rcases le_total (Real.pi * t / 2) m with h | h
    · exact hanti.antitoneOn ⟨(hmem t ht).1, h⟩ ⟨hm.1.le, le_rfl⟩ h
    · exact hmono.monotoneOn ⟨le_rfl, hm.2.le⟩ ⟨h, (hmem t ht).2⟩ h
  have hanti' : ∀ s ∈ Icc (1 / 2 : ℝ) 1, ∀ t ∈ Icc (1 / 2 : ℝ) 1, s ≤ t →
      Real.pi * t / 2 ≤ m → weight t ≤ weight s := by
    intro s hs t ht hst h
    have hst' : Real.pi * s / 2 ≤ Real.pi * t / 2 := by nlinarith
    rw [weight_eq, weight_eq]
    exact pow_le_pow_left₀ (by linarith [hge t ht]) (hanti.antitoneOn
      ⟨(hmem s hs).1, hst'.trans h⟩ ⟨(hmem t ht).1, h⟩ hst') 4
  have hmono' : ∀ s ∈ Icc (1 / 2 : ℝ) 1, ∀ t ∈ Icc (1 / 2 : ℝ) 1, s ≤ t →
      m ≤ Real.pi * s / 2 → weight s ≤ weight t := by
    intro s hs t ht hst h
    have hst' : Real.pi * s / 2 ≤ Real.pi * t / 2 := by nlinarith
    rw [weight_eq, weight_eq]
    exact pow_le_pow_left₀ (by linarith [hge s hs]) (hmono.monotoneOn
      ⟨h, (hmem s hs).2⟩ ⟨h.trans hst', (hmem t ht).2⟩ hst') 4
  have hhalf : (1 / 2 : ℝ) ∈ Icc (1 / 2 : ℝ) 1 := by constructor <;> norm_num
  have hone : (1 : ℝ) ∈ Icc (1 / 2 : ℝ) 1 := by constructor <;> norm_num
  have w1 : weight 1 = (Real.pi / 2) ^ 4 := by
    rw [weight_eq, mul_one, profile_endpoints.2]
  have w2 : weight (1 / 2) = (Real.pi / 2) ^ 4 := by
    rw [weight_eq, show Real.pi * (1 / 2) / 2 = Real.pi / 4 by ring, profile_endpoints.1]
  have hle : ∀ t ∈ Icc (1 / 2 : ℝ) 1, weight t ≤ (Real.pi / 2) ^ 4 := by
    intro t ht
    rcases le_total (Real.pi * t / 2) m with h | h
    · rw [← w2]; exact hanti' _ hhalf t ht ht.1 h
    · rw [← w1]; exact hmono' t ht _ hone ht.2 h
  refine ⟨fun t => if Real.pi * t / 2 ≤ m then -weight t else weight t - 2 * μ,
    fun s hs t ht hst => ?_, fun t ht => ⟨by rw [weight]; positivity, ?_⟩⟩
  · have hst' : Real.pi * s / 2 ≤ Real.pi * t / 2 := by nlinarith
    simp only
    by_cases h1 : Real.pi * t / 2 ≤ m
    · have h2 : Real.pi * s / 2 ≤ m := hst'.trans h1
      rw [ite_eq_left h1, ite_eq_left h2, abs_of_nonpos (by linarith [hanti' s hs t ht hst h1])]
      linarith
    · rw [ite_eq_right h1]
      by_cases h2 : Real.pi * s / 2 ≤ m
      · rw [ite_eq_left h2, abs_le]
        constructor <;> linarith [hμm s hs, hμm t ht]
      · rw [ite_eq_right h2, abs_of_nonneg (by linarith [hmono' s hs t ht hst (not_le.1 h2).le])]
        linarith
  · have h1 : ¬ Real.pi * 1 / 2 ≤ m := by rw [mul_one]; exact not_le.2 hm.2
    have hμ1 : (1.376 : ℝ) ^ 4 ≤ μ := pow_le_pow_left₀ (by norm_num) (profile_ge hmI) 4
    have hπ4 : (Real.pi / 2) ^ 4 ≤ (3.1416 / 2 : ℝ) ^ 4 :=
      pow_le_pow_left₀ (by positivity) (by linarith [Real.pi_lt_d4]) 4
    have hnum : 3 * (3.1416 / 2 : ℝ) ^ 4 - 2 * 1.376 ^ 4 ≤ 11.1 := by norm_num
    simp only [ite_eq_right h1, w1]
    by_cases h2 : Real.pi * t / 2 ≤ m
    · rw [ite_eq_left h2]; linarith [hle t ht]
    · rw [ite_eq_right h2]; linarith [pow_nonneg (div_nonneg hπ.le (by norm_num : (0:ℝ) ≤ 2)) 4]

end RBoundAndMihlin
