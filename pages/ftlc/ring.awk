# mawk -f ring.awk prints 120 frames of 32 lines each.
BEGIN {
    shades = ".,:;=+*#%@"
    pi = atan2(0, -1)
    for (i = 0; i < 120; i++) {
        a = i * pi / 60
        sa = sin(a); ca = cos(a); sb = sin(2*a); cb = cos(2*a)
        for (k = 0; k < 78*32; k++) {
            depth[k] = -100
            frame[k] = " "
        }
        # Walk around the ring and around the tube at each point.
        for (u = 0; u < 6.284; u += 0.045) {
            cu = cos(u); su = sin(u)
            for (v = 0; v < 6.284; v += 0.065) {
                cv = cos(v); sv = sin(v)
                r = 1.9 + cv*0.83
                x = r*cu
                y = r*su*ca - 0.83*sv*sa
                z = r*su*sa + 0.83*sv*ca
                col = int(39 + (x*cb - y*sb)*13)
                row = int(16 + (y*cb + x*sb)*5.65)
                k = col + row*78
                # Only the nearest point lights up a character cell.
                if (z <= depth[k]) continue
                depth[k] = z
                nx = cv*cu; ny = cv*su*ca - sv*sa; nz = cv*su*sa + sv*ca
                light = 0.38*(ny*sb - nx*cb) - 0.62*(ny*cb + nx*sb) + 0.68*nz
                frame[k] = substr(shades, 1 + int((1 + light)*4.95), 1)
            }
        }
        for (row = 0; row < 32; row++) {
            line = ""
            for (col = 0; col < 78; col++) line = line frame[col + row*78]
            print line
        }
    }
}
