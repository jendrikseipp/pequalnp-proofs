import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25889_aux

def rows : List (List Nat) := [[0,3,4],[5,7,8],[11,13,15],[16,13,18],[21,1,15],[23,24,15],[0,19,10],[16,8,6],[26,10,17],[28,19,24],[28,8,20],[3,9,5],[13,27,19],[4,20,16],[29,14,13],[21,29,19],[18,8,22],[2,29,5]]

def lit (i : Nat) := (rows.getD (i / 3) []).getD (i % 3) 0
def orig (i : Nat) := lit i / 2
def signBit (l : Nat) := l % 2 == 1
def img (f : Nat → Nat) (l : Nat) :=
  2 * (f (l / 2) / 2) + (f (l / 2) % 2 + l % 2) % 2

def nae (r : List Nat) (A : Nat → Bool) : Prop :=
  ∃ p : Nat, p < r.length ∧ ∃ q : Nat, q < r.length ∧
    (A (r.getD p 0 / 2) != signBit (r.getD p 0)) ≠
    (A (r.getD q 0 / 2) != signBit (r.getD q 0))

def good (X : Nat → Bool) (d : Nat) : Prop :=
  ∀ b : Bool, ∃ p : Nat, p < 3 ∧
    (X (3*d+p) != signBit (lit (3*d+p))) = b

theorem rowLen {d : Nat} (hd : d < 18) : (rows.getD d []).length = 3 := by
  have ok : ((List.range 18).all fun i => (rows.getD i []).length == 3) = true := by decide +kernel
  exact eq_of_beq (List.all_eq_true.mp ok d (List.mem_range.mpr hd))

theorem pullLen {r : List Nat} {f : Nat → Nat} {d : Nat} (hd : d < 18)
    (hr : r.map (img f) = rows.getD d []) : r.length = 3 := by
  simpa only [List.length_map] using (congrArg List.length hr).trans (rowLen hd)

theorem atPos {r : List Nat} {f : Nat → Nat} {d p : Nat} (hd : d < 18)
    (hr : r.map (img f) = rows.getD d []) (hp : p < 3) :
    img f (r.getD p 0) = lit (3*d+p) := by
  have h : p < r.length := by rw [pullLen hd hr]; exact hp
  unfold lit
  rw [show (3*d+p)/3 = d by omega, show (3*d+p)%3 = p by omega, ← hr]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]
  rfl

theorem atVar {r : List Nat} {f : Nat → Nat} {d p : Nat} (hd : d < 18)
    (hr : r.map (img f) = rows.getD d []) (hp : p < 3) :
    f (r.getD p 0 / 2) / 2 = orig (3*d+p) := by
  unfold orig
  rw [← atPos hd hr hp]
  unfold img
  omega

theorem xorSign (a l : Nat) (b : Bool) :
    ((b != signBit a) != signBit l) =
    (b != signBit (2 * (a / 2) + (a % 2 + l % 2) % 2)) := by
  unfold signBit
  rw [show (2 * (a / 2) + (a % 2 + l % 2) % 2) % 2 = (a % 2 + l % 2) % 2 by omega]
  rcases (show a % 2 = 0 ∨ a % 2 = 1 by omega) with ha | ha <;>
    rcases (show l % 2 = 0 ∨ l % 2 = 1 by omega) with hl | hl <;>
    rw [ha, hl] <;> cases b <;> decide

theorem liftRow {r : List Nat} {f : Nat → Nat} {d : Nat} (hd : d < 18)
    (hr : r.map (img f) = rows.getD d []) (B X : Nat → Bool)
    (hx : ∀ p, p < 3 → B (r.getD p 0 / 2) = X (3*d+p)) (hg : good X d) :
    nae r (fun w => B w != signBit (f w)) := by
  have aux (p : Nat) (hp : p < 3) :
      ((B (r.getD p 0 / 2) != signBit (f (r.getD p 0 / 2))) != signBit (r.getD p 0)) =
      (X (3*d+p) != signBit (lit (3*d+p))) := by
    rw [xorSign, hx p hp, ← atPos hd hr hp]
    rfl
  obtain ⟨p, hp, ep⟩ := hg false
  obtain ⟨q, hq, eq⟩ := hg true
  refine ⟨p, by rw [pullLen hd hr]; exact hp, q, by rw [pullLen hd hr]; exact hq, ?_⟩
  rw [aux p hp, aux q hq, ep, eq]
  decide

def deletion : List Nat := [27938,9520,9240,1112,26918,27014,5848,9528,9272,1592,25752,11552,1080,11556,9368,8660,7736,24724]

def testRow (X : Nat → Bool) (d : Nat) (b : Bool) :=
  (List.range 3).any fun p => (X (3*d+p) != signBit (lit (3*d+p))) == b

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem deletionCheck :
    ((List.range 18).all fun k => (List.range 18).all fun d =>
      let X := fun i => (deletion.getD k 0).testBit (orig i)
      d == k || (testRow X d false && testRow X d true)) = true := by decide +kernel

theorem deletionGood {k d : Nat} (hk : k < 18) (hd : d < 18) (hne : d ≠ k) :
    good (fun i => (deletion.getD k 0).testBit (orig i)) d := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp deletionCheck k (List.mem_range.mpr hk))
    d (List.mem_range.mpr hd)
  simp only [Bool.or_eq_true, beq_iff_eq, hne, false_or, Bool.and_eq_true] at h
  intro b
  have ht : testRow (fun i => (deletion.getD k 0).testBit (orig i)) d b = true := by
    cases b
    · exact h.1
    · exact h.2
  obtain ⟨p,hp,e⟩ := List.any_eq_true.mp ht
  exact ⟨p, List.mem_range.mp hp, eq_of_beq e⟩

theorem inverseIndex {n : Nat} (hn : n ≤ 18) (t : Nat → Nat)
    (hs : ∀ d, d < 18 → ∃ c, c < n ∧ t c = d) :
    n = 18 ∧ ∃ u : Nat → Nat, (∀ d, d < 18 → u d < n ∧ t (u d) = d) ∧
      (∀ c, c < n → u (t c) = c) := by
  have h : ∀ d, ∃ c, d < 18 → c < n ∧ t c = d := by
    intro d
    by_cases hd : d < 18
    · obtain ⟨c, hc⟩ := hs d hd
      exact ⟨c, fun _ => hc⟩
    · exact ⟨0, fun e => False.elim (hd e)⟩
  obtain ⟨u, hu⟩ := Classical.axiomOfChoice h
  have nd : ((List.range 18).map u).Nodup := by
    apply List.pairwise_map.mpr
    refine List.Pairwise.imp_of_mem ?_ List.nodup_range
    intro a b ha hb ne e
    exact ne (((hu a (List.mem_range.mp ha)).2.symm.trans (congrArg t e)).trans
      (hu b (List.mem_range.mp hb)).2)
  have sub : (List.range 18).map u ⊆ List.range n := by
    intro c hc
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
    exact List.mem_range.mpr (hu d (List.mem_range.mp hd)).1
  have lo := nd.length_le_of_subset sub
  simp only [List.length_map, List.length_range] at lo
  refine ⟨by omega, u, hu, ?_⟩
  intro c hc
  by_cases hm : c ∈ (List.range 18).map u
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hm
    rw [(hu d (List.mem_range.mp hd)).2]
  · have sub' : c :: (List.range 18).map u ⊆ List.range n := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hh
      · exact List.mem_range.mpr hc
      · exact sub hh
    have hlen := (List.nodup_cons.mpr ⟨hm, nd⟩).length_le_of_subset sub'
    simp only [List.length_cons, List.length_map, List.length_range] at hlen
    omega

def impossibleColoring (v : Nat → Nat) : Prop :=
  ∀ B : Nat → Bool, ¬ ∀ d, d < 18 → good (fun i => B (v i)) d

theorem toPositions (C : List (List Nat)) (f : Nat → Nat) (hn : C.length ≤ 18)
    (covers : ∀ w, w < C.length → ∃ c, c < C.length ∧
      ∃ p, p < (C.getD c []).length ∧ (C.getD c []).getD p 0 / 2 = w)
    (bad : ¬ ∃ A, ∀ c, c < C.length → nae (C.getD c []) A)
    (maps : ∀ c, c < C.length → ∃ d, d < 18 ∧ (C.getD c []).map (img f) = rows.getD d []) :
    ∃ v : Nat → Nat, (∀ i, i < 54 → f (v i) / 2 = orig i) ∧
      (∀ w, w < 18 → ∃ i, i < 54 ∧ v i = w) ∧ impossibleColoring v := by
  have h : ∀ c, ∃ d, c < C.length → d < 18 ∧ (C.getD c []).map (img f) = rows.getD d [] := by
    intro c
    by_cases hc : c < C.length
    · obtain ⟨d, hd⟩ := maps c hc
      exact ⟨d, fun _ => hd⟩
    · exact ⟨0, fun e => False.elim (hc e)⟩
  obtain ⟨t, ht⟩ := Classical.axiomOfChoice h
  have sur : ∀ k, k < 18 → ∃ c, c < C.length ∧ t c = k := by
    intro k hk
    apply Classical.byContradiction
    intro miss
    let B := fun w => (deletion.getD k 0).testBit (f w / 2)
    apply bad
    refine ⟨fun w => B w != signBit (f w), ?_⟩
    intro c hc
    obtain ⟨hd, hr⟩ := ht c hc
    refine liftRow hd hr B _ ?_ (deletionGood hk hd (fun e => miss ⟨c, hc, e⟩))
    intro p hp
    dsimp only [B]
    rw [atVar hd hr hp]
  obtain ⟨len, u, hu, ut⟩ := inverseIndex hn t sur
  let v := fun i : Nat => (C.getD (u (i/3)) []).getD (i%3) 0 / 2
  have pos (d p : Nat) (hp : p < 3) :
      v (3*d+p) = (C.getD (u d) []).getD p 0 / 2 := by
    dsimp only [v]
    rw [show (3*d+p)/3 = d by omega, show (3*d+p)%3 = p by omega]
  have mapped (d : Nat) (hd : d < 18) : (C.getD (u d) []).map (img f) = rows.getD d [] := by
    have e := (ht (u d) (hu d hd).1).2
    rw [(hu d hd).2] at e
    exact e
  refine ⟨v, ?_, ?_, ?_⟩
  · intro i hi
    have hd : i/3 < 18 := by omega
    have hp : i%3 < 3 := by omega
    have e := atVar hd (mapped _ hd) hp
    rw [show 3*(i/3)+i%3 = i by omega] at e
    exact e
  · intro w hw
    obtain ⟨c,hc,p,hp,e⟩ := covers w (by omega)
    obtain ⟨hd,hr⟩ := ht c hc
    rw [pullLen hd hr] at hp
    refine ⟨3*t c+p, by omega, ?_⟩
    rw [pos _ _ hp, ut c hc, e]
  · intro B hg
    apply bad
    refine ⟨fun w => B w != signBit (f w), ?_⟩
    intro c hc
    obtain ⟨hd,hr⟩ := ht c hc
    refine liftRow hd hr B _ ?_ (hg _ hd)
    intro p hp
    rw [pos _ _ hp, ut c hc]

def groups : List (List Nat) := [[0,13,18],[1,33,51],[2,3,35,39,53],[4,23],[5,22,31,34,49],[6,20,25],[7,10,36,44],[8,14,17,43],[9,21,26,41],[11,19,28,38,47,48],[12,32,40,45],[15,50],[16,29],[24,37],[27,30,42,46,52]]

theorem inGroup {i : Nat} (hi : i < 54) : i ∈ groups.getD (orig i) [] := by
  have h : ((List.range 54).all fun j => (groups.getD (orig j) []).contains j) = true := by
    decide +kernel
  exact List.contains_iff_mem.mp (List.all_eq_true.mp h i (List.mem_range.mpr hi))

def fixes (bits holes d : Nat) (b : Bool) : Bool :=
  (List.range 3).any fun p =>
    let i := 3*d+p
    !holes.testBit i && ((bits.testBit i != signBit (lit i)) == b)

def certificate (bits holes : Nat) (E : List (Nat × Nat)) : Bool :=
  ((List.range 18).all fun d => fixes bits holes d false && fixes bits holes d true) &&
  (List.range 54).all fun i => holes.testBit i || bits.testBit i ||
    (groups.getD (orig i) []).all fun j =>
      holes.testBit j || !bits.testBit j || E.contains (i,j)

def clash (v : Nat → Nat) : List (Nat × Nat) → Prop
  | [] => False
  | (i,j) :: es => v i = v j ∨ clash v es

theorem hasClash {v : Nat → Nat} {i j : Nat} {es : List (Nat × Nat)}
    (hm : (i,j) ∈ es) (he : v i = v j) : clash v es := by
  induction es with
  | nil => simp at hm
  | cons e es ih =>
    rcases List.mem_cons.mp hm with rfl | h
    · exact Or.inl he
    · exact Or.inr (ih h)

theorem forcePair {v f : Nat → Nat} (hv : ∀ i, i < 54 → f (v i) / 2 = orig i)
    (hbad : impossibleColoring v) (bits holes : Nat) (E : List (Nat × Nat))
    (ok : certificate bits holes E = true) : clash v E := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨rowsOk,edgesOk⟩ := Bool.and_eq_true_iff.mp ok
  let B := fun w => (List.range 54).any fun j =>
    v j == w && !holes.testBit j && bits.testBit j
  have agree (i : Nat) (hi : i < 54) (h : holes.testBit i = false) : B (v i) = bits.testBit i := by
    cases e : bits.testBit i with
    | true =>
      exact List.any_eq_true.mpr ⟨i, List.mem_range.mpr hi, by simp [h,e]⟩
    | false =>
      apply Bool.eq_false_iff.mpr
      intro hit
      obtain ⟨j,hj,hjv⟩ := List.any_eq_true.mp hit
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hjv
      have same : orig i = orig j := by
        rw [← hv i hi, ← hv j (List.mem_range.mp hj), hjv.1.1]
      have he := List.all_eq_true.mp edgesOk i (List.mem_range.mpr hi)
      simp only [h, e, Bool.false_or] at he
      rw [same] at he
      have hm := List.all_eq_true.mp he j (inGroup (List.mem_range.mp hj))
      simp only [hjv.1.2, hjv.2, Bool.not_true, Bool.false_or] at hm
      exact hn (hasClash (List.contains_iff_mem.mp hm) hjv.1.1.symm)
  apply hbad B
  intro d hd b
  have hr := Bool.and_eq_true_iff.mp (List.all_eq_true.mp rowsOk d (List.mem_range.mpr hd))
  have hf : fixes bits holes d b = true := by
    cases b
    · exact hr.1
    · exact hr.2
  obtain ⟨p,hp,hb⟩ := List.any_eq_true.mp hf
  have hp' := List.mem_range.mp hp
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hb
  refine ⟨p,hp',?_⟩
  dsimp only
  rw [agree _ (by omega) hb.1]
  exact hb.2

def agrees (v : Nat → Nat) : List (Nat × Nat) → Prop
  | [] => True
  | (i,j) :: es => v i = v j ∧ agrees v es

theorem agreeMem {v : Nat → Nat} {es : List (Nat × Nat)} {e : Nat × Nat}
    (h : agrees v es) (hm : e ∈ es) : v e.1 = v e.2 := by
  induction es with
  | nil => simp at hm
  | cons a es ih =>
    rcases List.mem_cons.mp hm with rfl | hm
    · exact h.1
    · exact ih h.2 hm

def coversBy (domain reps : List Nat) (edges : List (Nat × Nat)) :=
  domain.all fun i => reps.contains i ||
    edges.any fun e => e.1 == i && reps.contains e.2

theorem shrink {domain reps : List Nat} {edges : List (Nat × Nat)} {v : Nat → Nat}
    (hc : coversBy domain reps edges = true) (ha : agrees v edges) :
    domain.map v ⊆ reps.map v := by
  intro x hx
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp hc i hi) with hr | he
  · exact List.mem_map.mpr ⟨i, List.contains_iff_mem.mp hr, rfl⟩
  · obtain ⟨e,hm,hh⟩ := List.any_eq_true.mp he
    obtain ⟨ei,er⟩ := Bool.and_eq_true_iff.mp hh
    exact List.mem_map.mpr ⟨e.2, List.contains_iff_mem.mp er,
      (agreeMem ha hm).symm.trans (congrArg v (eq_of_beq ei))⟩

def initial : List (Nat × Nat) := [(18,0),(13,0),(33,1),(51,1),(39,2),(3,2),(35,2),(53,2),(23,4),(34,5),(22,5),(49,5),(31,5),(20,6),(25,6),(10,7),(36,7),(44,7),(17,8),(14,8),(43,8),(21,9),(26,9),(41,9),(19,11),(28,11),(38,11),(47,11),(48,11),(40,12),(32,12),(45,12),(50,15),(29,16),(37,24),(42,27),(52,27),(46,27),(30,27)]

def reps : List Nat := [0,1,2,4,5,6,7,8,9,11,12,15,16,24,27]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem firstCover : coversBy (List.range 54) reps initial = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem pin {v f : Nat → Nat} (hv : ∀ i, i < 54 → f (v i) / 2 = orig i)
    (hb : impossibleColoring v) : agrees v initial := by
  have e18 : v 18 = v 0 := by
    have h := forcePair hv hb (3491101070627395 + 1 * 4503599627370496) 8192 [(18,0)] (by decide +kernel)
    simp only [clash, or_false] at h
    exact h
  have e13 : v 13 = v 0 := by
    have h := forcePair hv hb (3455397007499854 + 3 * 4503599627370496) 0 [(0,13),(18,13)] (by decide +kernel)
    simp only [clash, or_false, or_self, e18] at h
    exact h.symm
  have e33 : v 33 = v 1 := by
    have h := forcePair hv hb (1239301256942144 + 1 * 4503599627370496) 2251799813685248 [(1,33)] (by decide +kernel)
    simp only [clash, or_false] at h
    exact h.symm
  have e51 : v 51 = v 1 := by
    have h := forcePair hv hb (2899054761754924 + 3 * 4503599627370496) 0 [(1,51),(33,51)] (by decide +kernel)
    simp only [clash, or_false, or_self, e33] at h
    exact h.symm
  have e39 : v 39 = v 2 := by
    have h := forcePair hv hb (3491101070627398 + 1 * 4503599627370496) (34359738376 + 2 * 4503599627370496) [(39,2)] (by decide +kernel)
    simp only [clash, or_false] at h
    exact h
  have e3 : v 3 = v 2 := by
    have h := forcePair hv hb 601594046452328 (34359738368 + 2 * 4503599627370496) [(2,3),(39,3)] (by decide +kernel)
    simp only [clash, or_false, or_self, e39] at h
    exact h.symm
  have e35 : v 35 = v 2 := by
    have h := forcePair hv hb 1164559028097600 (0 + 2 * 4503599627370496) [(2,35),(3,35),(39,35)] (by decide +kernel)
    simp only [clash, or_false, or_self, e3, e39] at h
    exact h.symm
  have e53 : v 53 = v 2 := by
    have h := forcePair hv hb (647254948069676 + 1 * 4503599627370496) 0 [(53,2),(53,3),(53,35),(53,39)] (by decide +kernel)
    simp only [clash, or_false, or_self, e3, e35, e39] at h
    exact h
  have e23 : v 23 = v 4 := by
    have h := forcePair hv hb 601594046452336 0 [(23,4)] (by decide +kernel)
    simp only [clash, or_false] at h
    exact h
  have e34 : v 34 = v 5 := by
    have h := forcePair hv hb 1164541848228416 562952105099264 [(5,34)] (by decide +kernel)
    simp only [clash, or_false] at h
    exact h.symm
  have e22 : v 22 = v 5 := by
    have h := forcePair hv hb 1164541856617072 562952100904960 [(22,5),(22,34)] (by decide +kernel)
    simp only [clash, or_false, or_self, e34] at h
    exact h
  have e49 : v 49 = v 5 := by
    have h := forcePair hv hb (2901243112604430 + 3 * 4503599627370496) 2147483648 [(5,49),(22,49),(34,49)] (by decide +kernel)
    simp only [clash, or_false, or_self, e22, e34] at h
    exact h.symm
  have e31 : v 31 = v 5 := by
    have h := forcePair hv hb (682956872110384 + 1 * 4503599627370496) 0 [(31,5),(31,22),(31,34),(31,49)] (by decide +kernel)
    simp only [clash, or_false, or_self, e22, e34, e49] at h
    exact h
  have e20 : v 20 = v 6 := by
    have h := forcePair hv hb 1048202620657072 33554432 [(6,20)] (by decide +kernel)
    simp only [clash, or_false] at h
    exact h.symm
  have e25 : v 25 = v 6 := by
    have h := forcePair hv hb 599394928824432 0 [(25,6),(25,20)] (by decide +kernel)
    simp only [clash, or_false, or_self, e20] at h
    exact h
  have e10 : v 10 = v 7 := by
    have h := forcePair hv hb 599394927775920 17660905521152 [(10,7)] (by decide +kernel)
    simp only [clash, or_false] at h
    exact h
  have e36 : v 36 = v 7 := by
    have h := forcePair hv hb 599326226124912 17592186044416 [(7,36),(10,36)] (by decide +kernel)
    simp only [clash, or_false, or_self, e10] at h
    exact h.symm
  have e44 : v 44 = v 7 := by
    have h := forcePair hv hb 625783206990128 0 [(7,44),(10,44),(36,44)] (by decide +kernel)
    simp only [clash, or_false, or_self, e10, e36] at h
    exact h.symm
  have e17 : v 17 = v 8 := by
    have h := forcePair hv hb 1039406561172720 8796093038592 [(8,17)] (by decide +kernel)
    simp only [clash, or_false] at h
    exact h.symm
  have e14 : v 14 = v 8 := by
    have h := forcePair hv hb (3455397007508046 + 3 * 4503599627370496) 8796093022208 [(8,14),(17,14)] (by decide +kernel)
    simp only [clash, or_false, or_self, e17] at h
    exact h.symm
  have e43 : v 43 = v 8 := by
    have h := forcePair hv hb 599394927923504 0 [(43,8),(43,14),(43,17)] (by decide +kernel)
    simp only [clash, or_false, or_self, e14, e17] at h
    exact h
  have e21 : v 21 = v 9 := by
    have h := forcePair hv hb 617055833298608 2199090364416 [(21,9)] (by decide +kernel)
    simp only [clash, or_false] at h
    exact h
  have e26 : v 26 = v 9 := by
    have h := forcePair hv hb 599395029487728 2199023255552 [(9,26),(21,26)] (by decide +kernel)
    simp only [clash, or_false, or_self, e21] at h
    exact h.symm
  have e41 : v 41 = v 9 := by
    have h := forcePair hv hb (1162909760655948 + 2 * 4503599627370496) 0 [(41,9),(41,21),(41,26)] (by decide +kernel)
    simp only [clash, or_false, or_self, e21, e26] at h
    exact h
  have e19 : v 19 = v 11 := by
    have h := forcePair hv hb 625715007675824 422487611408384 [(19,11)] (by decide +kernel)
    simp only [clash, or_false] at h
    exact h
  have e28 : v 28 = v 11 := by
    have h := forcePair hv hb (3464193871430414 + 3 * 4503599627370496) 422487342972928 [(11,28),(19,28)] (by decide +kernel)
    simp only [clash, or_false, or_self, e19] at h
    exact h.symm
  have e38 : v 38 = v 11 := by
    have h := forcePair hv hb 599532384555120 422212465065984 [(11,38),(19,38),(28,38)] (by decide +kernel)
    simp only [clash, or_false, or_self, e19, e28] at h
    exact h.symm
  have e47 : v 47 = v 11 := by
    have h := forcePair hv hb (733084435761068 + 2 * 4503599627370496) 281474976710656 [(11,47),(19,47),(28,47),(38,47)] (by decide +kernel)
    simp only [clash, or_false, or_self, e19, e28, e38] at h
    exact h.symm
  have e48 : v 48 = v 11 := by
    have h := forcePair hv hb 1866170585684080 0 [(48,11),(48,19),(48,28),(48,38),(48,47)] (by decide +kernel)
    simp only [clash, or_false, or_self, e19, e28, e38, e47] at h
    exact h
  have e40 : v 40 = v 12 := by
    have h := forcePair hv hb (3455397007495758 + 3 * 4503599627370496) 35188667056128 [(40,12)] (by decide +kernel)
    simp only [clash, or_false] at h
    exact h
  have e32 : v 32 = v 12 := by
    have h := forcePair hv hb (647770352537904 + 1 * 4503599627370496) 35184372088832 [(32,12),(32,40)] (by decide +kernel)
    simp only [clash, or_false, or_self, e40] at h
    exact h
  have e45 : v 45 = v 12 := by
    have h := forcePair hv hb (627531319494572 + 2 * 4503599627370496) 0 [(12,45),(32,45),(40,45)] (by decide +kernel)
    simp only [clash, or_false, or_self, e32, e40] at h
    exact h.symm
  have e50 : v 50 = v 15 := by
    have h := forcePair hv hb (3464193066025742 + 3 * 4503599627370496) 0 [(15,50)] (by decide +kernel)
    simp only [clash, or_false] at h
    exact h.symm
  have e29 : v 29 = v 16 := by
    have h := forcePair hv hb (3464193066124046 + 3 * 4503599627370496) 0 [(29,16)] (by decide +kernel)
    simp only [clash, or_false] at h
    exact h
  have e37 : v 37 = v 24 := by
    have h := forcePair hv hb 599394945601648 0 [(24,37)] (by decide +kernel)
    simp only [clash, or_false] at h
    exact h.symm
  have e42 : v 42 = v 30 := by
    have h := forcePair hv hb 612589067456816 (70368878395392 + 1 * 4503599627370496) [(30,42)] (by decide +kernel)
    simp only [clash, or_false] at h
    exact h.symm
  have e52 : v 52 = v 30 := by
    have h := forcePair hv hb (999236797417836 + 2 * 4503599627370496) 70368878395392 [(52,30),(52,42)] (by decide +kernel)
    simp only [clash, or_false, or_self, e42] at h
    exact h
  have e46 : v 46 = v 30 := by
    have h := forcePair hv hb (662715691583404 + 2 * 4503599627370496) 134217728 [(30,46),(42,46),(52,46)] (by decide +kernel)
    simp only [clash, or_false, or_self, e42, e52] at h
    exact h.symm
  have e30 : v 30 = v 27 := by
    have h := forcePair hv hb (3464193468777230 + 3 * 4503599627370496) 0 [(27,30),(27,42),(27,46),(27,52)] (by decide +kernel)
    simp only [clash, or_false, or_self, e42, e46, e52] at h
    exact h.symm
  exact ⟨e18, e13, e33, e51, e39, e3, e35, e53, e23, e34, e22, e49, e31, e20, e25, e10, e36, e44, e17, e14, e43, e21, e26, e41, e19, e28, e38, e47, e48, e40, e32, e45, e50, e29, e37, (e42.trans e30), (e52.trans e30), (e46.trans e30), e30, True.intro⟩

theorem noRoom {v f : Nat → Nat} (hv : ∀ i, i < 54 → f (v i) / 2 = orig i)
    (hs : ∀ w, w < 18 → ∃ i, i < 54 ∧ v i = w) (hb : impossibleColoring v) : False := by
  have ha := pin hv hb
  have sub : List.range 18 ⊆ reps.map v := by
    intro w hw
    obtain ⟨i,hi,he⟩ := hs w (List.mem_range.mp hw)
    exact shrink firstCover ha (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, he⟩)
  have size := List.nodup_range.length_le_of_subset sub
  rw [List.length_range, List.length_map, show reps.length = 15 by rfl] at size
  omega

end PEqualNP.Outside.L_lib_25889_aux

open PEqualNP.Outside.L_lib_25889_aux

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem PEqualNP.Outside.L_lib_25889 : ¬ (∀ (Cl : List (List ℕ)),
  Cl = [[0, 3, 4], [5, 7, 8], [11, 13, 15], [16, 13, 18], [21, 1, 15], [23, 24, 15], [0, 19, 10], [16, 8, 6], [26, 10, 17], [28, 19, 24], [28, 8, 20], [3, 9, 5], [13, 27, 19], [4, 20, 16], [29, 14, 13], [21, 29, 19], [18, 8, 22], [2, 29, 5]] →
  let naeL : List (List ℕ) → (ℕ → Bool) → ℕ → Prop := fun F A c =>
    ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
      (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
      (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))
  let bad : List (List ℕ) → Prop := fun F => ¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < F.length → naeL F A c
  let minl : List (List ℕ) → Prop := fun F =>
    ∀ c : ℕ, c < F.length → ∃ A : ℕ → Bool, ∀ d : ℕ, d < F.length → d ≠ c → naeL F A d
  let img : (ℕ → ℕ) → ℕ → ℕ := fun f l => 2 * (f (l / 2) / 2) + (f (l / 2) % 2 + l % 2) % 2
  let onto : List (List ℕ) → List (List ℕ) → (ℕ → ℕ) → Prop := fun Cp F f =>
    ∀ c : ℕ, c < Cp.length → ∃ d : ℕ, d < F.length ∧ (Cp.getD c []).map (img f) = F.getD d []
  let sq : List (List ℕ) → Prop := fun F =>
    (∀ c : ℕ, c < F.length → ∀ p : ℕ, p < (F.getD c []).length → (F.getD c []).getD p 0 / 2 < F.length) ∧
    (∀ v : ℕ, v < F.length → ∃ c : ℕ, c < F.length ∧ ∃ p : ℕ, p < (F.getD c []).length ∧ (F.getD c []).getD p 0 / 2 = v)
  let fold : List (List ℕ) → List (List ℕ) → (ℕ → ℕ) → Prop := fun Cp F f => sq Cp ∧ bad Cp ∧ minl Cp ∧ onto Cp F f
  ∃ (Cp : List (List ℕ)) (f : ℕ → ℕ), fold Cp Cl f ∧ Cp.length ≤ 18) := by
  intro h
  obtain ⟨C, f, ⟨sq, bad, _, onto⟩, hn⟩ := h rows rfl
  obtain ⟨v, hv, hs, hb⟩ := toPositions C f hn sq.2 bad onto
  exact noRoom hv hs hb
