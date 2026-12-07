import AxisRegistryBase
import AxisRawProof01
import LayerChecks01
import LayerGates01
set_option maxRecDepth 100000
namespace Bohr135.Axis.Raw.Batch01
def entry0 : Entry := ⟨299813603264428035327131648,304649306542886552025956352,2372377267103450011262772,0,0,0,controls[0]?.getD #[],stat0⟩
theorem verified0 : entry0.Verified := ⟨row0,stat0_valid,gap0,fun h => False.elim (Nat.not_lt_zero 0 h)⟩
def entry1 : Entry := ⟨304649306542886552025956352,309485009821345068724781056,1862430982184603622757891,0,0,0,controls[1]?.getD #[],stat1⟩
theorem verified1 : entry1.Verified := ⟨row1,stat1_valid,gap1,fun h => False.elim (Nat.not_lt_zero 0 h)⟩
def entry2 : Entry := ⟨309485009821345068724781056,314320713099803585423605760,1374652634497599593878592,0,0,0,controls[2]?.getD #[],stat2⟩
theorem verified2 : entry2.Verified := ⟨row2,stat2_valid,gap2,fun h => False.elim (Nat.not_lt_zero 0 h)⟩
def entry3 : Entry := ⟨314320713099803585423605760,319156416378262102122430464,907370121618151678447124,0,0,0,controls[3]?.getD #[],stat3⟩
theorem verified3 : entry3.Verified := ⟨row3,stat3_valid,gap3,fun h => False.elim (Nat.not_lt_zero 0 h)⟩
def entry4 : Entry := ⟨319156416378262102122430464,323992119656720618821255168,458802179795150132849398,0,0,0,controls[4]?.getD #[],stat4⟩
theorem verified4 : entry4.Verified := ⟨row4,stat4_valid,gap4,fun h => False.elim (Nat.not_lt_zero 0 h)⟩
def entry5 : Entry := ⟨323992119656720618821255168,328827822935179135520079872,31648780784606030642855,20918636498074766289186916,473758742505543809371461804,1184182734956607429322520,controls[5]?.getD #[],stat5⟩
theorem verified5 : entry5.Verified := ⟨row5,stat5_valid,gap5,fun _ => error5⟩
def entry6 : Entry := ⟨328827822935179135520079872,331245674574408393869492224,1896722875755561875178067,0,0,0,controls[6]?.getD #[],stat6⟩
theorem verified6 : entry6.Verified := ⟨row6,stat6_valid,gap6,fun h => False.elim (Nat.not_lt_zero 0 h)⟩
def entry7 : Entry := ⟨331245674574408393869492224,333663526213637652218904576,1704606658183877024262150,0,0,0,controls[7]?.getD #[],stat7⟩
theorem verified7 : entry7.Verified := ⟨row7,stat7_valid,gap7,fun h => False.elim (Nat.not_lt_zero 0 h)⟩
def entry8 : Entry := ⟨333663526213637652218904576,336081377852866910568316928,1517450532206052883042866,0,0,0,controls[8]?.getD #[],stat8⟩
theorem verified8 : entry8.Verified := ⟨row8,stat8_valid,gap8,fun h => False.elim (Nat.not_lt_zero 0 h)⟩
def entry9 : Entry := ⟨336081377852866910568316928,338499229492096168917729280,1335294794444295252943050,0,0,0,controls[9]?.getD #[],stat9⟩
theorem verified9 : entry9.Verified := ⟨row9,stat9_valid,gap9,fun h => False.elim (Nat.not_lt_zero 0 h)⟩
def entry10 : Entry := ⟨338499229492096168917729280,340917081131325427267141632,1158108517910903072726173,0,0,0,controls[10]?.getD #[],stat10⟩
theorem verified10 : entry10.Verified := ⟨row10,stat10_valid,gap10,fun h => False.elim (Nat.not_lt_zero 0 h)⟩
def entry11 : Entry := ⟨340917081131325427267141632,343334932770554685616553984,985859424148537834168321,0,0,0,controls[11]?.getD #[],stat11⟩
theorem verified11 : entry11.Verified := ⟨row11,stat11_valid,gap11,fun h => False.elim (Nat.not_lt_zero 0 h)⟩
def entry12 : Entry := ⟨343334932770554685616553984,345752784409783943965966336,818514683731345233687024,0,0,0,controls[12]?.getD #[],stat12⟩
theorem verified12 : entry12.Verified := ⟨row12,stat12_valid,gap12,fun h => False.elim (Nat.not_lt_zero 0 h)⟩
def entry13 : Entry := ⟨345752784409783943965966336,348170636049013202315378688,656041119374341287582243,0,0,0,controls[13]?.getD #[],stat13⟩
theorem verified13 : entry13.Verified := ⟨row13,stat13_valid,gap13,fun h => False.elim (Nat.not_lt_zero 0 h)⟩
def entry14 : Entry := ⟨348170636049013202315378688,350588487688242460664791040,498406638682086864970777,0,0,0,controls[14]?.getD #[],stat14⟩
theorem verified14 : entry14.Verified := ⟨row14,stat14_valid,gap14,fun h => False.elim (Nat.not_lt_zero 0 h)⟩
def entry15 : Entry := ⟨350588487688242460664791040,353006339327471719014203392,345550351530092194920157,0,0,0,controls[15]?.getD #[],stat15⟩
theorem verified15 : entry15.Verified := ⟨row15,stat15_valid,gap15,fun h => False.elim (Nat.not_lt_zero 0 h)⟩
def entry16 : Entry := ⟨353006339327471719014203392,355424190966700977363615744,196924311169459174167754,0,0,0,controls[16]?.getD #[],stat16⟩
theorem verified16 : entry16.Verified := ⟨row16,stat16_valid,gap16,fun h => False.elim (Nat.not_lt_zero 0 h)⟩
def entry17 : Entry := ⟨355424190966700977363615744,357842042605930235713028096,53041472969422574387385,21517130523831803533413968,301108937170541707274283116,1202924700889698753132373,controls[17]?.getD #[],stat17⟩
theorem verified17 : entry17.Verified := ⟨row17,stat17_valid,gap17,fun _ => error17⟩
def entry18 : Entry := ⟨357842042605930235713028096,359050968425544864887734272,1060728905917101275355795,0,0,0,controls[18]?.getD #[],stat18⟩
theorem verified18 : entry18.Verified := ⟨row18,stat18_valid,gap18,fun h => False.elim (Nat.not_lt_zero 0 h)⟩
def entry19 : Entry := ⟨359050968425544864887734272,360259894245159494062440448,993269651110647954380582,0,0,0,controls[19]?.getD #[],stat19⟩
theorem verified19 : entry19.Verified := ⟨row19,stat19_valid,gap19,fun h => False.elim (Nat.not_lt_zero 0 h)⟩
def block : List VerifiedEntry := [⟨entry0,verified0⟩,⟨entry1,verified1⟩,⟨entry2,verified2⟩,⟨entry3,verified3⟩,⟨entry4,verified4⟩,⟨entry5,verified5⟩,⟨entry6,verified6⟩,⟨entry7,verified7⟩,⟨entry8,verified8⟩,⟨entry9,verified9⟩,⟨entry10,verified10⟩,⟨entry11,verified11⟩,⟨entry12,verified12⟩,⟨entry13,verified13⟩,⟨entry14,verified14⟩,⟨entry15,verified15⟩,⟨entry16,verified16⟩,⟨entry17,verified17⟩,⟨entry18,verified18⟩,⟨entry19,verified19⟩]
end Bohr135.Axis.Raw.Batch01
