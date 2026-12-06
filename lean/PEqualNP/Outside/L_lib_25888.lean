import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25888_aux

def rows : List (List Nat) := [[1,3,5],[6,8,11],[12,11,15],[16,2,18],[4,12,21],[3,1,22],[1,17,8],[1,9,19],[24,12,23],[23,21,13],[3,27,29],[21,14,7],[6,29,5],[1,30,33],[26,25,34],[25,3,14],[1,36,9],[34,13,32],[28,18,33],[27,31,38],[3,26,18],[39,37,25],[4,31,1],[37,32,2]]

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

theorem rowLen {d : Nat} (hd : d < 24) : (rows.getD d []).length = 3 := by
  have ok : ((List.range 24).all fun i => (rows.getD i []).length == 3) = true := by decide +kernel
  exact eq_of_beq (List.all_eq_true.mp ok d (List.mem_range.mpr hd))

theorem pullLen {r : List Nat} {f : Nat → Nat} {d : Nat} (hd : d < 24)
    (hr : r.map (img f) = rows.getD d []) : r.length = 3 := by
  simpa only [List.length_map] using (congrArg List.length hr).trans (rowLen hd)

theorem atPos {r : List Nat} {f : Nat → Nat} {d p : Nat} (hd : d < 24)
    (hr : r.map (img f) = rows.getD d []) (hp : p < 3) :
    img f (r.getD p 0) = lit (3*d+p) := by
  have h : p < r.length := by rw [pullLen hd hr]; exact hp
  unfold lit
  rw [show (3*d+p)/3 = d by omega, show (3*d+p)%3 = p by omega, ← hr]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]
  rfl

theorem atVar {r : List Nat} {f : Nat → Nat} {d p : Nat} (hd : d < 24)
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

theorem liftRow {r : List Nat} {f : Nat → Nat} {d : Nat} (hd : d < 24)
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

def deletion : List Nat := [639592,652700,652732,394098,639596,653628,393842,652684,251596,639500,624132,640524,640516,558598,120460,640652,394946,251532,154250,657090,632324,132802,534022,624134]

def testRow (X : Nat → Bool) (d : Nat) (b : Bool) :=
  (List.range 3).any fun p => (X (3*d+p) != signBit (lit (3*d+p))) == b

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem deletionCheck :
    ((List.range 24).all fun k => (List.range 24).all fun d =>
      let X := fun i => (deletion.getD k 0).testBit (orig i)
      d == k || (testRow X d false && testRow X d true)) = true := by decide +kernel

theorem deletionGood {k d : Nat} (hk : k < 24) (hd : d < 24) (hne : d ≠ k) :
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

theorem inverseIndex {n : Nat} (hn : n ≤ 24) (t : Nat → Nat)
    (hs : ∀ d, d < 24 → ∃ c, c < n ∧ t c = d) :
    n = 24 ∧ ∃ u : Nat → Nat, (∀ d, d < 24 → u d < n ∧ t (u d) = d) ∧
      (∀ c, c < n → u (t c) = c) := by
  have h : ∀ d, ∃ c, d < 24 → c < n ∧ t c = d := by
    intro d
    by_cases hd : d < 24
    · obtain ⟨c, hc⟩ := hs d hd
      exact ⟨c, fun _ => hc⟩
    · exact ⟨0, fun e => False.elim (hd e)⟩
  obtain ⟨u, hu⟩ := Classical.axiomOfChoice h
  have nd : ((List.range 24).map u).Nodup := by
    apply List.pairwise_map.mpr
    refine List.Pairwise.imp_of_mem ?_ List.nodup_range
    intro a b ha hb ne e
    exact ne (((hu a (List.mem_range.mp ha)).2.symm.trans (congrArg t e)).trans
      (hu b (List.mem_range.mp hb)).2)
  have sub : (List.range 24).map u ⊆ List.range n := by
    intro c hc
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
    exact List.mem_range.mpr (hu d (List.mem_range.mp hd)).1
  have lo := nd.length_le_of_subset sub
  simp only [List.length_map, List.length_range] at lo
  refine ⟨by omega, u, hu, ?_⟩
  intro c hc
  by_cases hm : c ∈ (List.range 24).map u
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hm
    rw [(hu d (List.mem_range.mp hd)).2]
  · have sub' : c :: (List.range 24).map u ⊆ List.range n := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hh
      · exact List.mem_range.mpr hc
      · exact sub hh
    have hlen := (List.nodup_cons.mpr ⟨hm, nd⟩).length_le_of_subset sub'
    simp only [List.length_cons, List.length_map, List.length_range] at hlen
    omega

def impossibleColoring (v : Nat → Nat) : Prop :=
  ∀ B : Nat → Bool, ¬ ∀ d, d < 24 → good (fun i => B (v i)) d

theorem toPositions (C : List (List Nat)) (f : Nat → Nat) (hn : C.length ≤ 24)
    (covers : ∀ w, w < C.length → ∃ c, c < C.length ∧
      ∃ p, p < (C.getD c []).length ∧ (C.getD c []).getD p 0 / 2 = w)
    (bad : ¬ ∃ A, ∀ c, c < C.length → nae (C.getD c []) A)
    (maps : ∀ c, c < C.length → ∃ d, d < 24 ∧ (C.getD c []).map (img f) = rows.getD d []) :
    ∃ v : Nat → Nat, (∀ i, i < 72 → f (v i) / 2 = orig i) ∧
      (∀ w, w < 24 → ∃ i, i < 72 ∧ v i = w) ∧ impossibleColoring v := by
  have h : ∀ c, ∃ d, c < C.length → d < 24 ∧ (C.getD c []).map (img f) = rows.getD d [] := by
    intro c
    by_cases hc : c < C.length
    · obtain ⟨d, hd⟩ := maps c hc
      exact ⟨d, fun _ => hd⟩
    · exact ⟨0, fun e => False.elim (hc e)⟩
  obtain ⟨t, ht⟩ := Classical.axiomOfChoice h
  have sur : ∀ k, k < 24 → ∃ c, c < C.length ∧ t c = k := by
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
  have mapped (d : Nat) (hd : d < 24) : (C.getD (u d) []).map (img f) = rows.getD d [] := by
    have e := (ht (u d) (hu d hd).1).2
    rw [(hu d hd).2] at e
    exact e
  refine ⟨v, ?_, ?_, ?_⟩
  · intro i hi
    have hd : i/3 < 24 := by omega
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

def groups : List (List Nat) := [[0,16,18,21,39,48,68],[1,10,15,30,46,60,71],[2,12,38,66],[3,35,36],[4,20,22,50],[5,7],[6,13,25,29,52],[8,34,47],[9,19],[11,23,55,62],[14,28,33],[17,26,27],[24,43,45,65],[31,42,57,61],[32,37,54],[40,58,67],[41,53,56,70],[44,51],[49,64,69],[59,63]]

theorem inGroup {i : Nat} (hi : i < 72) : i ∈ groups.getD (orig i) [] := by
  have h : ((List.range 72).all fun j => (groups.getD (orig j) []).contains j) = true := by
    decide +kernel
  exact List.contains_iff_mem.mp (List.all_eq_true.mp h i (List.mem_range.mpr hi))

def fixes (bits holes d : Nat) (b : Bool) : Bool :=
  (List.range 3).any fun p =>
    let i := 3*d+p
    !holes.testBit i && ((bits.testBit i != signBit (lit i)) == b)

def certificate (bits holes : Nat) (E : List (Nat × Nat)) : Bool :=
  ((List.range 24).all fun d => fixes bits holes d false && fixes bits holes d true) &&
  (List.range 72).all fun i => holes.testBit i || bits.testBit i ||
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

theorem forcePair {v f : Nat → Nat} (hv : ∀ i, i < 72 → f (v i) / 2 = orig i)
    (hbad : impossibleColoring v) (bits holes : Nat) (E : List (Nat × Nat))
    (ok : certificate bits holes E = true) : clash v E := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨rowsOk,edgesOk⟩ := Bool.and_eq_true_iff.mp ok
  let B := fun w => (List.range 72).any fun j =>
    v j == w && !holes.testBit j && bits.testBit j
  have agree (i : Nat) (hi : i < 72) (h : holes.testBit i = false) : B (v i) = bits.testBit i := by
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

def initial : List (Nat × Nat) := [(39,0),(48,0),(16,0),(68,0),(21,18),(10,1),(30,1),(46,1),(60,1),(71,1),(15,1),(12,2),(38,2),(66,2),(36,3),(35,3),(22,4),(50,20),(7,5),(25,6),(13,6),(29,6),(52,6),(34,8),(47,8),(19,9),(55,11),(62,11),(23,11),(28,14),(33,14),(27,17),(26,17),(43,24),(45,24),(65,24),(61,31),(42,31),(57,31),(37,32),(54,32),(58,40),(67,40),(56,41),(53,41),(70,41),(51,44),(64,49),(69,49),(63,59)]

def reps : List Nat := [0,18,1,2,3,4,20,5,6,8,9,11,14,17,24,31,32,40,41,44,49,59]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem firstCover : coversBy (List.range 72) reps initial = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem pin {v f : Nat → Nat} (hv : ∀ i, i < 72 → f (v i) / 2 = orig i)
    (hb : impossibleColoring v) : agrees v initial := by
  have e39 : v 39 = v 0 := by
    have h := forcePair hv hb (2526430181383430 + 582984 * 4503599627370496) (281474979135488 + 65536 * 4503599627370496) [(0,39)] (by decide +kernel)
    simp only [clash, or_false] at h
    exact h.symm
  have e48 : v 48 = v 0 := by
    have h := forcePair hv hb (917239364758762 + 922911 * 4503599627370496) (2424832 + 65536 * 4503599627370496) [(0,48),(39,48)] (by decide +kernel)
    simp only [clash, or_false, or_self, e39] at h
    exact h.symm
  have e16 : v 16 = v 0 := by
    have h := forcePair hv hb (3325500609064259 + 660745 * 4503599627370496) (2359296 + 65536 * 4503599627370496) [(16,0),(16,39),(16,48)] (by decide +kernel)
    simp only [clash, or_false, or_self, e39, e48] at h
    exact h
  have e68 : v 68 = v 0 := by
    have h := forcePair hv hb (285568659433705 + 298207 * 4503599627370496) 2359296 [(68,0),(68,16),(68,39),(68,48)] (by decide +kernel)
    simp only [clash, or_false, or_self, e16, e39, e48] at h
    exact h
  have e21 : v 21 = v 18 := by
    have h := forcePair hv hb (192962431046412 + 322294 * 4503599627370496) (282024732590081 + 65536 * 4503599627370496) [(18,21)] (by decide +kernel)
    simp only [clash, or_false] at h
    exact h.symm
  have e10 : v 10 = v 1 := by
    have h := forcePair hv hb (1691191202032370 + 398367 * 4503599627370496) (70369817952256 + 524544 * 4503599627370496) [(10,1)] (by decide +kernel)
    simp only [clash, or_false] at h
    exact h
  have e30 : v 30 = v 1 := by
    have h := forcePair hv hb (1692433219344916 + 447578 * 4503599627370496) (70368744210432 + 524544 * 4503599627370496) [(1,30),(10,30)] (by decide +kernel)
    simp only [clash, or_false, or_self, e10] at h
    exact h.symm
  have e46 : v 46 = v 1 := by
    have h := forcePair hv hb (1903800941575164 + 447583 * 4503599627370496) (32768 + 524544 * 4503599627370496) [(1,46),(10,46),(30,46)] (by decide +kernel)
    simp only [clash, or_false, or_self, e10, e30] at h
    exact h.symm
  have e60 : v 60 = v 1 := by
    have h := forcePair hv hb (1696832339597844 + 450554 * 4503599627370496) (32768 + 524288 * 4503599627370496) [(1,60),(10,60),(30,60),(46,60)] (by decide +kernel)
    simp only [clash, or_false, or_self, e10, e30, e46] at h
    exact h.symm
  have e71 : v 71 = v 1 := by
    have h := forcePair hv hb (73952097491974 + 314842 * 4503599627370496) 32768 [(71,1),(71,10),(71,30),(71,46),(71,60)] (by decide +kernel)
    simp only [clash, or_false, or_self, e10, e30, e46, e60] at h
    exact h
  have e15 : v 15 = v 1 := by
    have h := forcePair hv hb (1178099015914172 + 322294 * 4503599627370496) 0 [(1,15),(10,15),(30,15),(46,15),(60,15),(71,15)] (by decide +kernel)
    simp only [clash, or_false, or_self, e10, e30, e46, e60, e71] at h
    exact h.symm
  have e12 : v 12 = v 2 := by
    have h := forcePair hv hb (1129443831063292 + 297175 * 4503599627370496) (274877906944 + 16384 * 4503599627370496) [(12,2)] (by decide +kernel)
    simp only [clash, or_false] at h
    exact h
  have e38 : v 38 = v 2 := by
    have h := forcePair hv hb (1692298993226260 + 430166 * 4503599627370496) (0 + 16384 * 4503599627370496) [(38,2),(38,12)] (by decide +kernel)
    simp only [clash, or_false, or_self, e12] at h
    exact h
  have e66 : v 66 = v 2 := by
    have h := forcePair hv hb (75053756636166 + 528296 * 4503599627370496) 0 [(66,2),(66,12),(66,38)] (by decide +kernel)
    simp only [clash, or_false, or_self, e12, e38] at h
    exact h
  have e36 : v 36 = v 3 := by
    have h := forcePair hv hb (1318827981296404 + 322294 * 4503599627370496) 34359738368 [(3,36)] (by decide +kernel)
    simp only [clash, or_false] at h
    exact h.symm
  have e35 : v 35 = v 3 := by
    have h := forcePair hv hb (3792732968972 + 314590 * 4503599627370496) 0 [(35,3),(35,36)] (by decide +kernel)
    simp only [clash, or_false, or_self, e36] at h
    exact h
  have e22 : v 22 = v 4 := by
    have h := forcePair hv hb (192962433143564 + 322294 * 4503599627370496) 1125899907891200 [(4,22)] (by decide +kernel)
    simp only [clash, or_false] at h
    exact h.symm
  have e50 : v 50 = v 20 := by
    have h := forcePair hv hb (4169375783382338 + 660745 * 4503599627370496) 4194320 [(20,50)] (by decide +kernel)
    simp only [clash, or_false] at h
    exact h.symm
  have e7 : v 7 = v 5 := by
    have h := forcePair hv hb (1318862341034812 + 322294 * 4503599627370496) 0 [(7,5)] (by decide +kernel)
    simp only [clash, or_false] at h
    exact h
  have e25 : v 25 = v 6 := by
    have h := forcePair hv hb (1318862341035004 + 322294 * 4503599627370496) (536879104 + 1 * 4503599627370496) [(25,6)] (by decide +kernel)
    simp only [clash, or_false] at h
    exact h
  have e13 : v 13 = v 6 := by
    have h := forcePair hv hb (2524505834581250 + 533768 * 4503599627370496) (536870912 + 1 * 4503599627370496) [(6,13),(25,13)] (by decide +kernel)
    simp only [clash, or_false, or_self, e25] at h
    exact h.symm
  have e29 : v 29 = v 6 := by
    have h := forcePair hv hb (3818771191820 + 314590 * 4503599627370496) (0 + 1 * 4503599627370496) [(6,29),(13,29),(25,29)] (by decide +kernel)
    simp only [clash, or_false, or_self, e13, e25] at h
    exact h.symm
  have e52 : v 52 = v 6 := by
    have h := forcePair hv hb (2457954242550028 + 320607 * 4503599627370496) 0 [(6,52),(13,52),(25,52),(29,52)] (by decide +kernel)
    simp only [clash, or_false, or_self, e13, e25, e29] at h
    exact h.symm
  have e34 : v 34 = v 8 := by
    have h := forcePair hv hb (1178124852679356 + 322294 * 4503599627370496) 140737488355328 [(8,34)] (by decide +kernel)
    simp only [clash, or_false] at h
    exact h.symm
  have e47 : v 47 = v 8 := by
    have h := forcePair hv hb (3844272576780 + 314590 * 4503599627370496) 0 [(47,8),(47,34)] (by decide +kernel)
    simp only [clash, or_false, or_self, e34] at h
    exact h
  have e19 : v 19 = v 9 := by
    have h := forcePair hv hb (4028612262538482 + 660745 * 4503599627370496) 0 [(9,19)] (by decide +kernel)
    simp only [clash, or_false] at h
    exact h.symm
  have e55 : v 55 = v 11 := by
    have h := forcePair hv hb (1765819471668978 + 922427 * 4503599627370496) (8388608 + 1024 * 4503599627370496) [(11,55)] (by decide +kernel)
    simp only [clash, or_false] at h
    exact h.symm
  have e62 : v 62 = v 11 := by
    have h := forcePair hv hb (1133882377787924 + 314106 * 4503599627370496) 8388608 [(62,11),(62,55)] (by decide +kernel)
    simp only [clash, or_false, or_self, e55] at h
    exact h
  have e23 : v 23 = v 11 := by
    have h := forcePair hv hb (192962437337868 + 322294 * 4503599627370496) 0 [(11,23),(55,23),(62,23)] (by decide +kernel)
    simp only [clash, or_false, or_self, e55, e62] at h
    exact h.symm
  have e28 : v 28 = v 14 := by
    have h := forcePair hv hb (74770288774146 + 528296 * 4503599627370496) 8589934592 [(14,28)] (by decide +kernel)
    simp only [clash, or_false] at h
    exact h.symm
  have e33 : v 33 = v 14 := by
    have h := forcePair hv hb (3818502772748 + 314590 * 4503599627370496) 0 [(33,14),(33,28)] (by decide +kernel)
    simp only [clash, or_false, or_self, e28] at h
    exact h
  have e27 : v 27 = v 17 := by
    have h := forcePair hv hb (1178098948641468 + 322294 * 4503599627370496) 67108864 [(17,27)] (by decide +kernel)
    simp only [clash, or_false] at h
    exact h.symm
  have e26 : v 26 = v 17 := by
    have h := forcePair hv hb (2457954880092492 + 320607 * 4503599627370496) 0 [(17,26),(27,26)] (by decide +kernel)
    simp only [clash, or_false, or_self, e27] at h
    exact h.symm
  have e43 : v 43 = v 24 := by
    have h := forcePair hv hb (2493722210135362 + 528297 * 4503599627370496) (35184372088832 + 8192 * 4503599627370496) [(24,43)] (by decide +kernel)
    simp only [clash, or_false] at h
    exact h.symm
  have e45 : v 45 = v 24 := by
    have h := forcePair hv hb (179766133020940 + 314590 * 4503599627370496) (0 + 8192 * 4503599627370496) [(24,45),(43,45)] (by decide +kernel)
    simp only [clash, or_false, or_self, e43] at h
    exact h.symm
  have e65 : v 65 = v 24 := by
    have h := forcePair hv hb (2480525923118402 + 533769 * 4503599627370496) 0 [(24,65),(43,65),(45,65)] (by decide +kernel)
    simp only [clash, or_false, or_self, e43, e45] at h
    exact h.symm
  have e61 : v 61 = v 31 := by
    have h := forcePair hv hb (3584427055108 + 314586 * 4503599627370496) (4398046511104 + 32 * 4503599627370496) [(61,31)] (by decide +kernel)
    simp only [clash, or_false] at h
    exact h
  have e42 : v 42 = v 31 := by
    have h := forcePair hv hb (192960289331468 + 322782 * 4503599627370496) (0 + 32 * 4503599627370496) [(31,42),(61,42)] (by decide +kernel)
    simp only [clash, or_false, or_self, e61] at h
    exact h.symm
  have e57 : v 57 = v 31 := by
    have h := forcePair hv hb (2480525923118402 + 527785 * 4503599627370496) 0 [(31,57),(42,57),(61,57)] (by decide +kernel)
    simp only [clash, or_false, or_self, e42, e61] at h
    exact h.symm
  have e37 : v 37 = v 32 := by
    have h := forcePair hv hb (3586574538756 + 314586 * 4503599627370496) (0 + 4 * 4503599627370496) [(37,32)] (by decide +kernel)
    simp only [clash, or_false] at h
    exact h
  have e54 : v 54 = v 32 := by
    have h := forcePair hv hb (2524741990780170 + 533768 * 4503599627370496) 0 [(54,32),(54,37)] (by decide +kernel)
    simp only [clash, or_false, or_self, e37] at h
    exact h
  have e58 : v 58 = v 40 := by
    have h := forcePair hv hb (2480525923118402 + 527817 * 4503599627370496) (0 + 32768 * 4503599627370496) [(40,58)] (by decide +kernel)
    simp only [clash, or_false] at h
    exact h.symm
  have e67 : v 67 = v 40 := by
    have h := forcePair hv hb (75053756636166 + 577448 * 4503599627370496) 0 [(40,67),(58,67)] (by decide +kernel)
    simp only [clash, or_false, or_self, e58] at h
    exact h.symm
  have e56 : v 56 = v 41 := by
    have h := forcePair hv hb (1133882377785876 + 51936 * 4503599627370496) (0 + 262146 * 4503599627370496) [(56,41)] (by decide +kernel)
    simp only [clash, or_false] at h
    exact h
  have e53 : v 53 = v 41 := by
    have h := forcePair hv hb (2457954242550028 + 58460 * 4503599627370496) (0 + 262144 * 4503599627370496) [(53,41),(53,56)] (by decide +kernel)
    simp only [clash, or_false, or_self, e56] at h
    exact h
  have e70 : v 70 = v 41 := by
    have h := forcePair hv hb (73952097524742 + 576986 * 4503599627370496) 0 [(70,41),(70,53),(70,56)] (by decide +kernel)
    simp only [clash, or_false, or_self, e53, e56] at h
    exact h
  have e51 : v 51 = v 44 := by
    have h := forcePair hv hb (206154428864780 + 320606 * 4503599627370496) 0 [(51,44)] (by decide +kernel)
    simp only [clash, or_false] at h
    exact h
  have e64 : v 64 = v 49 := by
    have h := forcePair hv hb (2480525923118402 + 529673 * 4503599627370496) (0 + 131072 * 4503599627370496) [(49,64)] (by decide +kernel)
    simp only [clash, or_false] at h
    exact h.symm
  have e69 : v 69 = v 49 := by
    have h := forcePair hv hb (73952097524742 + 970202 * 4503599627370496) 0 [(49,69),(64,69)] (by decide +kernel)
    simp only [clash, or_false, or_self, e64] at h
    exact h.symm
  have e63 : v 63 = v 59 := by
    have h := forcePair hv hb (2480525923118402 + 527625 * 4503599627370496) 0 [(59,63)] (by decide +kernel)
    simp only [clash, or_false] at h
    exact h.symm
  exact ⟨e39, e48, e16, e68, e21, e10, e30, e46, e60, e71, e15, e12, e38, e66, e36, e35, e22, e50, e7, e25, e13, e29, e52, e34, e47, e19, e55, e62, e23, e28, e33, e27, e26, e43, e45, e65, e61, e42, e57, e37, e54, e58, e67, e56, e53, e70, e51, e64, e69, e63, True.intro⟩

theorem noRoom {v f : Nat → Nat} (hv : ∀ i, i < 72 → f (v i) / 2 = orig i)
    (hs : ∀ w, w < 24 → ∃ i, i < 72 ∧ v i = w) (hb : impossibleColoring v) : False := by
  have ha := pin hv hb
  have sub : List.range 24 ⊆ reps.map v := by
    intro w hw
    obtain ⟨i,hi,he⟩ := hs w (List.mem_range.mp hw)
    exact shrink firstCover ha (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, he⟩)
  have size := List.nodup_range.length_le_of_subset sub
  rw [List.length_range, List.length_map, show reps.length = 22 by rfl] at size
  omega

end PEqualNP.Outside.L_lib_25888_aux

open PEqualNP.Outside.L_lib_25888_aux

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem PEqualNP.Outside.L_lib_25888 : ¬ (∀ (Cl : List (List ℕ)),
  Cl = [[1, 3, 5], [6, 8, 11], [12, 11, 15], [16, 2, 18], [4, 12, 21], [3, 1, 22], [1, 17, 8], [1, 9, 19], [24, 12, 23], [23, 21, 13], [3, 27, 29], [21, 14, 7], [6, 29, 5], [1, 30, 33], [26, 25, 34], [25, 3, 14], [1, 36, 9], [34, 13, 32], [28, 18, 33], [27, 31, 38], [3, 26, 18], [39, 37, 25], [4, 31, 1], [37, 32, 2]] →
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
  ∃ (Cp : List (List ℕ)) (f : ℕ → ℕ), fold Cp Cl f ∧ Cp.length ≤ 24) := by
  intro h
  obtain ⟨C, f, ⟨sq, bad, _, onto⟩, hn⟩ := h rows rfl
  obtain ⟨v, hv, hs, hb⟩ := toPositions C f hn sq.2 bad onto
  exact noRoom hv hs hb
