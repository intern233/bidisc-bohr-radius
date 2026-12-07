import CenterAnchorParameters
import CenterAnchorBand0
import CenterAnchorBand1
import CenterAnchorBand2
import CenterAnchorBand3
import CenterAnchorBand4
import CenterAnchorBand5
import CenterAnchorBand6
namespace BidiscBohr.Anchor.Center
def rowAt (i : Nat) : Array Cell :=
  if i < 80 then
    if i < 40 then
      if i < 20 then
        if i < 10 then
          if i < 5 then
            if i < 2 then
              if i < 1 then
                row0
              else
                row1
            else
              if i < 3 then
                row2
              else
                if i < 4 then
                  row3
                else
                  row4
          else
            if i < 7 then
              if i < 6 then
                row5
              else
                row6
            else
              if i < 8 then
                row7
              else
                if i < 9 then
                  row8
                else
                  row9
        else
          if i < 15 then
            if i < 12 then
              if i < 11 then
                row10
              else
                row11
            else
              if i < 13 then
                row12
              else
                if i < 14 then
                  row13
                else
                  row14
          else
            if i < 17 then
              if i < 16 then
                row15
              else
                row16
            else
              if i < 18 then
                row17
              else
                if i < 19 then
                  row18
                else
                  row19
      else
        if i < 30 then
          if i < 25 then
            if i < 22 then
              if i < 21 then
                row20
              else
                row21
            else
              if i < 23 then
                row22
              else
                if i < 24 then
                  row23
                else
                  row24
          else
            if i < 27 then
              if i < 26 then
                row25
              else
                row26
            else
              if i < 28 then
                row27
              else
                if i < 29 then
                  row28
                else
                  row29
        else
          if i < 35 then
            if i < 32 then
              if i < 31 then
                row30
              else
                row31
            else
              if i < 33 then
                row32
              else
                if i < 34 then
                  row33
                else
                  row34
          else
            if i < 37 then
              if i < 36 then
                row35
              else
                row36
            else
              if i < 38 then
                row37
              else
                if i < 39 then
                  row38
                else
                  row39
    else
      if i < 60 then
        if i < 50 then
          if i < 45 then
            if i < 42 then
              if i < 41 then
                row40
              else
                row41
            else
              if i < 43 then
                row42
              else
                if i < 44 then
                  row43
                else
                  row44
          else
            if i < 47 then
              if i < 46 then
                row45
              else
                row46
            else
              if i < 48 then
                row47
              else
                if i < 49 then
                  row48
                else
                  row49
        else
          if i < 55 then
            if i < 52 then
              if i < 51 then
                row50
              else
                row51
            else
              if i < 53 then
                row52
              else
                if i < 54 then
                  row53
                else
                  row54
          else
            if i < 57 then
              if i < 56 then
                row55
              else
                row56
            else
              if i < 58 then
                row57
              else
                if i < 59 then
                  row58
                else
                  row59
      else
        if i < 70 then
          if i < 65 then
            if i < 62 then
              if i < 61 then
                row60
              else
                row61
            else
              if i < 63 then
                row62
              else
                if i < 64 then
                  row63
                else
                  row64
          else
            if i < 67 then
              if i < 66 then
                row65
              else
                row66
            else
              if i < 68 then
                row67
              else
                if i < 69 then
                  row68
                else
                  row69
        else
          if i < 75 then
            if i < 72 then
              if i < 71 then
                row70
              else
                row71
            else
              if i < 73 then
                row72
              else
                if i < 74 then
                  row73
                else
                  row74
          else
            if i < 77 then
              if i < 76 then
                row75
              else
                row76
            else
              if i < 78 then
                row77
              else
                if i < 79 then
                  row78
                else
                  row79
  else
    if i < 120 then
      if i < 100 then
        if i < 90 then
          if i < 85 then
            if i < 82 then
              if i < 81 then
                row80
              else
                row81
            else
              if i < 83 then
                row82
              else
                if i < 84 then
                  row83
                else
                  row84
          else
            if i < 87 then
              if i < 86 then
                row85
              else
                row86
            else
              if i < 88 then
                row87
              else
                if i < 89 then
                  row88
                else
                  row89
        else
          if i < 95 then
            if i < 92 then
              if i < 91 then
                row90
              else
                row91
            else
              if i < 93 then
                row92
              else
                if i < 94 then
                  row93
                else
                  row94
          else
            if i < 97 then
              if i < 96 then
                row95
              else
                row96
            else
              if i < 98 then
                row97
              else
                if i < 99 then
                  row98
                else
                  row99
      else
        if i < 110 then
          if i < 105 then
            if i < 102 then
              if i < 101 then
                row100
              else
                row101
            else
              if i < 103 then
                row102
              else
                if i < 104 then
                  row103
                else
                  row104
          else
            if i < 107 then
              if i < 106 then
                row105
              else
                row106
            else
              if i < 108 then
                row107
              else
                if i < 109 then
                  row108
                else
                  row109
        else
          if i < 115 then
            if i < 112 then
              if i < 111 then
                row110
              else
                row111
            else
              if i < 113 then
                row112
              else
                if i < 114 then
                  row113
                else
                  row114
          else
            if i < 117 then
              if i < 116 then
                row115
              else
                row116
            else
              if i < 118 then
                row117
              else
                if i < 119 then
                  row118
                else
                  row119
    else
      if i < 140 then
        if i < 130 then
          if i < 125 then
            if i < 122 then
              if i < 121 then
                row120
              else
                row121
            else
              if i < 123 then
                row122
              else
                if i < 124 then
                  row123
                else
                  row124
          else
            if i < 127 then
              if i < 126 then
                row125
              else
                row126
            else
              if i < 128 then
                row127
              else
                if i < 129 then
                  row128
                else
                  row129
        else
          if i < 135 then
            if i < 132 then
              if i < 131 then
                row130
              else
                row131
            else
              if i < 133 then
                row132
              else
                if i < 134 then
                  row133
                else
                  row134
          else
            if i < 137 then
              if i < 136 then
                row135
              else
                row136
            else
              if i < 138 then
                row137
              else
                if i < 139 then
                  row138
                else
                  row139
      else
        if i < 150 then
          if i < 145 then
            if i < 142 then
              if i < 141 then
                row140
              else
                row141
            else
              if i < 143 then
                row142
              else
                if i < 144 then
                  row143
                else
                  row144
          else
            if i < 147 then
              if i < 146 then
                row145
              else
                row146
            else
              if i < 148 then
                row147
              else
                if i < 149 then
                  row148
                else
                  row149
        else
          if i < 155 then
            if i < 152 then
              if i < 151 then
                row150
              else
                row151
            else
              if i < 153 then
                row152
              else
                if i < 154 then
                  row153
                else
                  row154
          else
            if i < 158 then
              if i < 156 then
                row155
              else
                if i < 157 then
                  row156
                else
                  row157
            else
              if i < 159 then
                row158
              else
                if i < 160 then
                  row159
                else
                  row160
def rows : Array (Array Cell) := Array.ofFn (fun k : Fin 161 => rowAt k)
end BidiscBohr.Anchor.Center
