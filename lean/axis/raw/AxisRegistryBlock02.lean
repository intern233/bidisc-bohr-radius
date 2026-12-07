import AxisRegistryBase
import AxisRawProof02
import LayerChecks02
import LayerGates02
set_option maxRecDepth 100000
namespace Bohr135.Axis.Raw.Batch02
def entry0 : Entry := ⟨360259894245159494062440448,361468820064774123237146624,926944172591908502414483,0,0,0,controls[0]?.getD #[],stat0⟩
theorem verified0 : entry0.Verified := ⟨row0,stat0_valid,gap0,fun h => False.elim (Nat.not_lt_zero 0 h)⟩
def entry1 : Entry := ⟨361468820064774123237146624,362677745884388752411852800,861755546632358588349714,0,0,0,controls[1]?.getD #[],stat1⟩
theorem verified1 : entry1.Verified := ⟨row1,stat1_valid,gap1,fun h => False.elim (Nat.not_lt_zero 0 h)⟩
def entry2 : Entry := ⟨362677745884388752411852800,363886671704003381586558976,797701996030657958274409,0,0,0,controls[2]?.getD #[],stat2⟩
theorem verified2 : entry2.Verified := ⟨row2,stat2_valid,gap2,fun h => False.elim (Nat.not_lt_zero 0 h)⟩
def entry3 : Entry := ⟨363886671704003381586558976,365095597523618010761265152,734779406043172802615885,0,0,0,controls[3]?.getD #[],stat3⟩
theorem verified3 : entry3.Verified := ⟨row3,stat3_valid,gap3,fun h => False.elim (Nat.not_lt_zero 0 h)⟩
def entry4 : Entry := ⟨365095597523618010761265152,366304523343232639935971328,672983633432928993618535,0,0,0,controls[4]?.getD #[],stat4⟩
theorem verified4 : entry4.Verified := ⟨row4,stat4_valid,gap4,fun h => False.elim (Nat.not_lt_zero 0 h)⟩
def entry5 : Entry := ⟨366304523343232639935971328,367513449162847269110677504,612310517638185022381942,0,0,0,controls[5]?.getD #[],stat5⟩
theorem verified5 : entry5.Verified := ⟨row5,stat5_valid,gap5,fun h => False.elim (Nat.not_lt_zero 0 h)⟩
def entry6 : Entry := ⟨367513449162847269110677504,368722374982461898285383680,552755571195568680381421,0,0,0,controls[6]?.getD #[],stat6⟩
theorem verified6 : entry6.Verified := ⟨row6,stat6_valid,gap6,fun h => False.elim (Nat.not_lt_zero 0 h)⟩
def entry7 : Entry := ⟨368722374982461898285383680,369931300802076527460089856,494315016013650692121835,0,0,0,controls[7]?.getD #[],stat7⟩
theorem verified7 : entry7.Verified := ⟨row7,stat7_valid,gap7,fun h => False.elim (Nat.not_lt_zero 0 h)⟩
def entry8 : Entry := ⟨369931300802076527460089856,371140226621691156634796032,436984860953005811552551,0,0,0,controls[8]?.getD #[],stat8⟩
theorem verified8 : entry8.Verified := ⟨row8,stat8_valid,gap8,fun h => False.elim (Nat.not_lt_zero 0 h)⟩
def entry9 : Entry := ⟨371140226621691156634796032,372349152441305785809502208,380760808273049217445521,0,0,0,controls[9]?.getD #[],stat9⟩
theorem verified9 : entry9.Verified := ⟨row9,stat9_valid,gap9,fun h => False.elim (Nat.not_lt_zero 0 h)⟩
def entry10 : Entry := ⟨372349152441305785809502208,373558078260920414984208384,325638501740813315631623,0,0,0,controls[10]?.getD #[],stat10⟩
theorem verified10 : entry10.Verified := ⟨row10,stat10_valid,gap10,fun h => False.elim (Nat.not_lt_zero 0 h)⟩
def entry11 : Entry := ⟨373558078260920414984208384,374767004080535044158914560,271613649347560205831855,0,0,0,controls[11]?.getD #[],stat11⟩
theorem verified11 : entry11.Verified := ⟨row11,stat11_valid,gap11,fun h => False.elim (Nat.not_lt_zero 0 h)⟩
def entry12 : Entry := ⟨374767004080535044158914560,375975929900149673333620736,218682471466411255725486,0,0,0,controls[12]?.getD #[],stat12⟩
theorem verified12 : entry12.Verified := ⟨row12,stat12_valid,gap12,fun h => False.elim (Nat.not_lt_zero 0 h)⟩
def entry13 : Entry := ⟨375975929900149673333620736,377184855719764302508326912,166840826163696183930352,0,0,0,controls[13]?.getD #[],stat13⟩
theorem verified13 : entry13.Verified := ⟨row13,stat13_valid,gap13,fun h => False.elim (Nat.not_lt_zero 0 h)⟩
def entry14 : Entry := ⟨377184855719764302508326912,378393781539378931683033088,116084363144825771252672,21745273773593896915400542,197757425024059138232378937,1295795459540205324502835,controls[14]?.getD #[],stat14⟩
theorem verified14 : entry14.Verified := ⟨row14,stat14_valid,gap14,fun _ => error14⟩
def entry15 : Entry := ⟨378393781539378931683033088,379602707358993560857739264,66408837681021831314866,21750499306558039298317032,194942206947205267483487879,1301791593657080654920450,controls[15]?.getD #[],stat15⟩
theorem verified15 : entry15.Verified := ⟨row15,stat15_valid,gap15,fun _ => error15⟩
def entry16 : Entry := ⟨379602707358993560857739264,380811633178608190032445440,17809400132086308930307,21755299182414452118260676,192113372896532917320205507,1307843034332237010110225,controls[16]?.getD #[],stat16⟩
theorem verified16 : entry16.Verified := ⟨row16,stat16_valid,gap16,fun _ => error16⟩
def entry17 : Entry := ⟨380811633178608190032445440,381416096088415504619798528,545820626847535897172014,0,0,0,controls[17]?.getD #[],stat17⟩
theorem verified17 : entry17.Verified := ⟨row17,stat17_valid,gap17,fun h => False.elim (Nat.not_lt_zero 0 h)⟩
def entry18 : Entry := ⟨381416096088415504619798528,382020558998222819207151616,522476813608934782192364,0,0,0,controls[18]?.getD #[],stat18⟩
theorem verified18 : entry18.Verified := ⟨row18,stat18_valid,gap18,fun h => False.elim (Nat.not_lt_zero 0 h)⟩
def entry19 : Entry := ⟨382020558998222819207151616,382625021908030133794504704,499396818403246813321279,0,0,0,controls[19]?.getD #[],stat19⟩
theorem verified19 : entry19.Verified := ⟨row19,stat19_valid,gap19,fun h => False.elim (Nat.not_lt_zero 0 h)⟩
def block : List VerifiedEntry := [⟨entry0,verified0⟩,⟨entry1,verified1⟩,⟨entry2,verified2⟩,⟨entry3,verified3⟩,⟨entry4,verified4⟩,⟨entry5,verified5⟩,⟨entry6,verified6⟩,⟨entry7,verified7⟩,⟨entry8,verified8⟩,⟨entry9,verified9⟩,⟨entry10,verified10⟩,⟨entry11,verified11⟩,⟨entry12,verified12⟩,⟨entry13,verified13⟩,⟨entry14,verified14⟩,⟨entry15,verified15⟩,⟨entry16,verified16⟩,⟨entry17,verified17⟩,⟨entry18,verified18⟩,⟨entry19,verified19⟩]
end Bohr135.Axis.Raw.Batch02
